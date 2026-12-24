"""Adaptador de solo lectura para python-atFunctions (ISAS/JAXA) en VIDA Pathfinder.

Integra atMissionTimeInit, atPolDegToVect, atSun, atEarthOccult y atEarthElev
con validaciones explícitas de dominio, unidades, época de misión, interpolación
sin extrapolación y separación estricta entre visibilidad geométrica, cobertura
GTI y calidad instrumental.

Licencia del código propio: MITNC-1.0 (Miguel Elías Flores).
La biblioteca python-atFunctions y HEASoft conservan sus licencias originales.
"""

from __future__ import annotations

import csv
import hashlib
import io
import math
import os
from pathlib import Path
from typing import Any

import numpy as np
from astropy.io import fits
from astropy.time import Time, TimeDelta
from astropy.utils import iers
from scipy.interpolate import CubicHermiteSpline
from scipy.optimize import brentq
from scipy.spatial.transform import Rotation

iers.conf.auto_download = False

C_KM_S = 299792.458
R_EARTH_KM = 6378.137
R_POLAR_KM = 6357.0
R_ATM100_KM = 6478.137

EXPECTED_PYD_SHA256 = (
    "c884a46fd9f1f49ace476454dd7bd765bdb17ca0f20deaaf7ee9a75369f1fcf6"
)

# Épocas MJDREF nominales (escala TT) por misión.
MJDREF_MISION = {
    "SUZAKU": 51544.0,
    "SWIFT": 51910.00074287037,
    "FERMI": 51910.00074287037,
}

# Normales de los 12 detectores NaI de Fermi/GBM en coordenadas de la nave (FSSC).
FERMI_NAI_NORMALS_AZ_ZEN = [
    (45.89, 20.58),
    (45.11, 45.31),
    (58.44, 90.21),
    (314.87, 45.24),
    (303.15, 90.27),
    (3.35, 89.79),
    (224.93, 20.43),
    (224.62, 46.18),
    (236.61, 89.97),
    (135.19, 45.55),
    (123.73, 90.42),
    (183.74, 90.32),
]
FERMI_NAI_NAMES = "0123456789ab"

ETIQUETAS_OCULTACION = {
    0: "CIELO_DESPEJADO",
    1: "TIERRA_OSCURA",
    2: "TIERRA_ILUMINADA",
}


class ErrorAdaptadorAtFunctions(Exception):
    """Clase base para errores explícitos del adaptador geométrico."""


class ErrorIntegridadBinario(ErrorAdaptadorAtFunctions):
    """La extensión compilada atFunctions.pyd no coincide con la huella esperada."""


class ErrorDominioEntrada(ErrorAdaptadorAtFunctions):
    """Entradas físicas inválidas (unidades, signo, coordenadas o dimensiones)."""


class ErrorDominioOrbital(ErrorAdaptadorAtFunctions):
    """Tiempo fuera de dominio orbital o huecos sin interpolación válida."""


class ErrorRelojMision(ErrorAdaptadorAtFunctions):
    """Época MJDREF, escala TIMESYS o tabla leapsec.fits inválida o incompatible."""


def sha256_archivo(ruta: Path | str) -> str:
    """Calcula la huella SHA-256 de un archivo local."""
    p = Path(ruta)
    with p.open("rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest().lower()


def cargar_limites_protegidos(raiz_proyecto: Path) -> set[str]:
    """Lee rutas protegidas de LIMITES.csv para impedir accesos accidentales."""
    lim_path = raiz_proyecto / "RELEVO-ANTIGRAVITY-20261223" / "LIMITES.csv"
    rutas: set[str] = set()
    if not lim_path.is_file():
        return rutas
    with lim_path.open("r", encoding="utf-8") as fh:
        reader = csv.reader(fh)
        next(reader, None)
        for row in reader:
            if row and row[0].strip():
                rutas.add(row[0].strip().replace("\\", "/"))
    return rutas


def verificar_ruta_abierta(ruta: Path, raiz_proyecto: Path, limites: set[str]) -> Path:
    """Falla explícitamente si la ruta pertenece a un área reservada en LIMITES.csv."""
    try:
        rel = ruta.resolve().relative_to(raiz_proyecto.resolve()).as_posix()
    except ValueError:
        return ruta
    for lim in limites:
        if rel == lim or rel.startswith(lim + "/"):
            raise PermissionError(f"RUTA_PROTEGIDA_LIMITES: {rel}")
    return ruta


def abrir_fits_solo_lectura(origen: Path | str | bytes):
    """Abre un FITS desde bytes en memoria o archivo local sin mmap."""
    if isinstance(origen, (bytes, bytearray, memoryview)):
        return fits.open(io.BytesIO(bytes(origen)), mode="readonly", memmap=False)
    return fits.open(Path(origen), mode="readonly", memmap=False)


def inicializar_atfunctions(
    ruta_jaxa_pkg: Path | str | None = None,
    ruta_leapsec: Path | str | None = None,
    verificar_hash: bool = True,
) -> tuple[Any, dict[str, Any]]:
    """Valida SHA-256 de atFunctions.pyd, inicializa leapsec.fits y devuelve módulo + metadatos."""
    import sys

    if ruta_jaxa_pkg is not None:
        pkg_str = str(Path(ruta_jaxa_pkg).resolve())
        if pkg_str not in sys.path:
            sys.path.insert(0, pkg_str)

    pyd_esperado = None
    if ruta_jaxa_pkg is not None:
        pyd_esperado = Path(ruta_jaxa_pkg) / "atFunctions" / "atFunctions.pyd"
        if not pyd_esperado.is_file():
            raise ErrorIntegridadBinario(f"NO_EXISTE_PYD: {pyd_esperado}")
        if verificar_hash:
            h_pyd = sha256_archivo(pyd_esperado)
            if h_pyd != EXPECTED_PYD_SHA256:
                raise ErrorIntegridadBinario(
                    f"SHA256_PYD_DISTINTO: {h_pyd} != {EXPECTED_PYD_SHA256}"
                )

    import atFunctions as at  # type: ignore

    pyd_real = Path(at.atFunctions.__file__).resolve()
    h_real = sha256_archivo(pyd_real)
    if verificar_hash and h_real != EXPECTED_PYD_SHA256:
        raise ErrorIntegridadBinario(
            f"SHA256_PYD_IMPORTADO_DISTINTO: {pyd_real} ({h_real}) != {EXPECTED_PYD_SHA256}"
        )

    if ruta_leapsec is None:
        headas = os.environ.get("HEADAS", "")
        if not headas:
            raise ErrorRelojMision("MISSING_LEAPSEC_FITS: HEADAS no está definido y ruta_leapsec es None")
        leap_path = Path(headas) / "refdata" / "leapsec.fits"
    else:
        leap_path = Path(ruta_leapsec)

    if not leap_path.is_file():
        raise ErrorRelojMision(f"MISSING_LEAPSEC_FITS: {leap_path}")

    try:
        with fits.open(leap_path, mode="readonly", memmap=False) as hd:
            if len(hd) < 2 or "MJD" not in hd[1].columns.names:
                raise ErrorRelojMision(f"INVALID_LEAPSEC_FITS: {leap_path}")
    except ErrorRelojMision:
        raise
    except Exception as exc:
        raise ErrorRelojMision(f"UNREADABLE_LEAPSEC_FITS: {leap_path}: {exc}") from exc

    status = at.atMissionTimeInit(str(leap_path), 0)
    if isinstance(status, (int, float)) and status != 0:
        raise ErrorRelojMision(f"AT_MISSION_TIME_INIT_FAILED: status={status}")
    if isinstance(status, str) and not Path(status).is_file():
        raise ErrorRelojMision(f"AT_MISSION_TIME_INIT_BAD_PATH: {status}")

    meta = {
        "distribucion": "python-atFunctions-0.3.0",
        "version_interna": str(getattr(at, "VERSION", "desconocida")),
        "heasoft_fuentes": "6.37.1",
        "archivo_pyd": str(pyd_real),
        "sha256_pyd": h_real,
        "leapsec_fits": str(leap_path.resolve()),
        "sha256_leapsec": sha256_archivo(leap_path),
    }
    return at, meta


def validar_epoca_mision(
    mision: str,
    mjdrefi: float | int,
    mjdreff: float,
    timesys: str,
    timezero: float = 0.0,
    timeunit: str = "s",
    tolerancia_dias: float = 0.01,
) -> float:
    """Valida que TIMESYS, TIMEUNIT, TIMEZERO y MJDREF correspondan a la misión."""
    m = str(mision).strip().upper()
    if m not in MJDREF_MISION:
        raise ErrorRelojMision(f"UNKNOWN_MISSION: {mision}")
    if str(timesys).strip().upper() != "TT":
        raise ErrorRelojMision(f"INCOMPATIBLE_TIMESYS: {m} requiere TT, recibido {timesys!r}")
    if str(timeunit).strip().lower() not in ("s", "sec", "second", "seconds"):
        raise ErrorRelojMision(f"INCOMPATIBLE_TIMEUNIT: {timeunit!r}")
    if not math.isfinite(float(timezero)):
        raise ErrorRelojMision(f"INVALID_TIMEZERO: {timezero!r}")
    mjdref = float(mjdrefi) + float(mjdreff)
    esperado = MJDREF_MISION[m]
    if abs(mjdref - esperado) > tolerancia_dias:
        raise ErrorRelojMision(
            f"INCOMPATIBLE_MJDREF: misión {m} espera {esperado:.11f}, recibido {mjdref:.11f}"
        )
    return mjdref


def mjdref_desde_header(header: Any, mision: str | None = None) -> Time:
    """Construye el objeto astropy Time de referencia TT validando cabecera FITS."""
    timesys = header.get("TIMESYS", "")
    timeunit = header.get("TIMEUNIT", "s")
    timezero = float(header.get("TIMEZERO", 0.0))
    if "MJDREFI" in header:
        mjdrefi = header["MJDREFI"]
        mjdreff = float(header.get("MJDREFF", 0.0))
    elif "MJDREF" in header:
        val = float(header["MJDREF"])
        mjdrefi = math.floor(val)
        mjdreff = val - mjdrefi
    else:
        raise ErrorRelojMision("MISSING_MJDREF_IN_HEADER")

    if mision is not None:
        validar_epoca_mision(mision, mjdrefi, mjdreff, timesys, timezero=timezero, timeunit=timeunit)
    elif str(timesys).strip().upper() != "TT":
        raise ErrorRelojMision(f"INCOMPATIBLE_TIMESYS: esperado TT, recibido {timesys!r}")

    return Time(float(mjdrefi), float(mjdreff), format="mjd", scale="tt")


def met_desde_utc(header: Any, utc_iso: str, mision: str | None = None, at: Any = None) -> dict[str, Any]:
    """Convierte UTC ISO-8601 a tiempo de misión (MET) en TT, verificando contra atMJDToMission si aplica."""
    ref = mjdref_desde_header(header, mision=mision)
    u = Time(str(utc_iso).replace("Z", ""), format="isot", scale="utc")
    met = float((u.tt - ref).sec)
    info: dict[str, Any] = {
        "utc": u.isot + "Z",
        "mjd_tt": float(u.tt.mjd),
        "mjd_utc": float(u.utc.mjd),
        "met_s": met,
        "timesys": "TT",
        "mjdref": float(ref.tt.mjd),
    }
    if at is not None and mision and mision.upper() == "SUZAKU":
        met_at = float(at.atMJDToMission(51544.0, float(u.utc.mjd)))
        diff_us = (met_at - met) * 1.0e6
        if abs(met_at - met) >= 1.0e-3:
            raise ErrorRelojMision(f"SUZAKU_MET_MISMATCH: {met_at} vs {met} (diff={diff_us:.1f} us)")
        info["met_at_s"] = met_at
        info["diferencia_at_vs_astropy_us"] = diff_us
    return info


def vector_fuente_j2000(
    at: Any,
    ra_deg: float,
    dec_deg: float,
    vector_control: np.ndarray | list[float] | None = None,
) -> np.ndarray:
    """Convierte (RA, Dec) FK5 J2000 en grados a vector unitario mediante atPolDegToVect."""
    ra = float(ra_deg)
    dec = float(dec_deg)
    if not (math.isfinite(ra) and math.isfinite(dec)):
        raise ErrorDominioEntrada(f"INVALID_SKY_COORDS: ra={ra_deg}, dec={dec_deg}")
    if abs(dec) > 90.0:
        raise ErrorDominioEntrada(f"INVALID_SKY_COORDS: dec fuera de [-90, 90]: {dec}")

    ra_rad = math.radians(ra)
    dec_rad = math.radians(dec)
    n_cart = np.array(
        [
            math.cos(ra_rad) * math.cos(dec_rad),
            math.sin(ra_rad) * math.cos(dec_rad),
            math.sin(dec_rad),
        ],
        dtype=float,
    )
    n_at = np.asarray(at.atPolDegToVect(1.0, ra, dec), dtype=float)
    if n_at.shape != (3,) or not np.all(np.isfinite(n_at)):
        raise ErrorDominioEntrada("AT_POL_DEG_TO_VECT_INVALID_OUTPUT")
    if float(np.linalg.norm(n_at - n_cart)) >= 1.0e-12:
        raise ErrorDominioEntrada(
            f"AT_POL_DEG_TO_VECT_MISMATCH: diff={np.linalg.norm(n_at - n_cart)}"
        )

    if vector_control is not None:
        vc = np.asarray(vector_control, dtype=float)
        if vc.shape != (3,) or not np.all(np.isfinite(vc)):
            raise ErrorDominioEntrada("INVALID_CONTROL_VECTOR")
        norm_vc = float(np.linalg.norm(vc))
        if abs(norm_vc - 1.0) > 1.0e-6:
            raise ErrorDominioEntrada(f"NON_UNIT_CONTROL_VECTOR: norm={norm_vc}")
        if float(np.dot(n_at, vc)) < 0.0:
            raise ErrorDominioEntrada(
                f"VECTOR_SIGN_INVERTED: dot={float(np.dot(n_at, vc)):.6f}"
            )
        if float(np.linalg.norm(n_at - vc)) > 1.0e-5:
            raise ErrorDominioEntrada(
                f"VECTOR_MISMATCH: dist={float(np.linalg.norm(n_at - vc)):.6e}"
            )
    return n_at


def validar_posicion_km(r_km: np.ndarray | list[float], regimen: str = "GENERAL") -> np.ndarray:
    """Valida que la posición geocéntrica esté en km y en el régimen orbital esperado."""
    arr = np.asarray(r_km, dtype=float)
    if arr.ndim == 0 or arr.shape[-1] != 3:
        raise ErrorDominioEntrada(f"INVALID_POSITION_SHAPE: {arr.shape}")
    if not np.all(np.isfinite(arr)):
        raise ErrorDominioEntrada("NON_FINITE_POSITION")

    rad = np.linalg.norm(arr, axis=-1)
    if np.any(rad <= R_EARTH_KM):
        raise ErrorDominioEntrada(f"INSIDE_EARTH_RADIUS: min_r={float(np.min(rad)):.3f} km")

    reg = str(regimen).strip().upper()
    if reg == "LEO":
        if np.any(rad > 20000.0):
            raise ErrorDominioEntrada(
                f"UNITS_METERS_SUSPECTED_LEO: max_r={float(np.max(rad)):.3f} (¿metros en lugar de km?)"
            )
        if np.any((rad < 6450.0) | (rad > 8500.0)):
            raise ErrorDominioEntrada(
                f"LEO_RADIUS_OUT_OF_RANGE: [{float(np.min(rad)):.1f}, {float(np.max(rad)):.1f}] km"
            )
    elif reg == "L1":
        if np.any(rad > 5.0e7):
            raise ErrorDominioEntrada(
                f"UNITS_METERS_SUSPECTED_L1: max_r={float(np.max(rad)):.3e} (¿metros en lugar de km?)"
            )
        if np.any((rad < 1.0e5) | (rad > 2.5e6)):
            raise ErrorDominioEntrada(
                f"L1_RADIUS_OUT_OF_RANGE: [{float(np.min(rad)):.1f}, {float(np.max(rad)):.1f}] km"
            )
    else:
        if np.any(rad > 3.0e6):
            raise ErrorDominioEntrada(
                f"UNITS_METERS_OR_DEEP_SPACE_OUT_OF_DOMAIN: max_r={float(np.max(rad)):.3e}"
            )
    return arr


def elevacion_geometrica_indep(
    r_km: np.ndarray, n_unit: np.ndarray, radio_tierra_km: float = R_EARTH_KM
) -> np.ndarray:
    """Fórmula geométrica independiente: ángulo fuente-nadir menos semidiámetro terrestre."""
    r = np.asarray(r_km, dtype=float)
    n = np.asarray(n_unit, dtype=float)
    rad = np.linalg.norm(r, axis=-1)
    cruz = np.linalg.norm(np.cross(r, n), axis=-1)
    punto = -np.sum(r * n, axis=-1)
    return np.degrees(np.arctan2(cruz, punto) - np.arcsin(radio_tierra_km / rad))


class OrbitaSuzaku:
    """Interpolador orbital de Suzaku (PAR_ORBIT) con pesos WEIGHT, Hermite y control lineal."""

    def __init__(
        self,
        origen: Path | str | bytes,
        utc_ref: str,
        ancho_s: float = 1650.0,
        at: Any = None,
        nombre_archivo: str | None = None,
    ):
        self.nave = "SUZAKU"
        self.regimen = "LEO"
        self.nombre_archivo = nombre_archivo or (Path(origen).name if not isinstance(origen, bytes) else "suzaku.orb.gz")
        with abrir_fits_solo_lectura(origen) as hd:
            p = hd["PAR_ORBIT"]
            d = p.data
            if p.header.get("RADECSYS") != "FK5" or float(p.header.get("EQUINOX", 0)) != 2000.0:
                raise ErrorDominioEntrada("SUZAKU_ORBIT_FRAME_INVALID")
            if not all(p.columns[v].unit == "km" for v in "XYZ"):
                raise ErrorDominioEntrada("SUZAKU_ORBIT_POS_UNITS_NOT_KM")
            if not all(p.columns["V" + v].unit == "km/s" for v in "XYZ"):
                raise ErrorDominioEntrada("SUZAKU_ORBIT_VEL_UNITS_NOT_KM_S")
            self.ref = mjdref_desde_header(p.header, mision="SUZAKU")
            self.reloj = met_desde_utc(p.header, utc_ref, mision="SUZAKU", at=at)
            self.met = float(self.reloj["met_s"])
            sec = np.asarray(d["TIME"], dtype=float) - self.met
            use = np.abs(sec) <= float(ancho_s) + 150.0
            if int(np.sum(use)) < 4:
                raise ErrorDominioOrbital("SUZAKU_ORBIT_INSUFFICIENT_ROWS")
            t = sec[use]
            w = np.asarray(d["WEIGHT"][use], dtype=float)
            vec = np.column_stack([np.asarray(d[c][use], dtype=float) for c in ["X", "Y", "Z", "VX", "VY", "VZ"]])

        self.t = np.unique(t)
        if len(self.t) < 4:
            raise ErrorDominioOrbital("SUZAKU_ORBIT_INSUFFICIENT_UNIQUE_TIMES")
        max_paso = float(np.max(np.diff(self.t)))
        if max_paso > 60.001:
            raise ErrorDominioOrbital(f"SUZAKU_ORBIT_GAP: max_dt={max_paso:.3f} s")

        r_avg = []
        disp = []
        for ti in self.t:
            mask = t == ti
            wi = w[mask]
            if float(np.min(wi)) < 0.0 or abs(float(np.sum(wi)) - 1.0) >= 0.002:
                raise ErrorDominioEntrada(f"SUZAKU_WEIGHT_INVALID at t={ti}")
            r_avg.append(np.average(vec[mask], axis=0, weights=wi))
            disp.append(float(np.linalg.norm(np.ptp(vec[mask, :3], axis=0))))

        arr = np.asarray(r_avg, dtype=float)
        self.x = validar_posicion_km(arr[:, :3], regimen="LEO")
        self.v = arr[:, 3:]
        self._hermite = CubicHermiteSpline(self.t, self.x, self.v, extrapolate=False)
        self.t_min = float(self.t[0])
        self.t_max = float(self.t[-1])
        self.procedencia = {
            "archivo": self.nombre_archivo,
            "mision": "SUZAKU",
            "hdu": "PAR_ORBIT",
            "marco": "FK5_J2000",
            "unidades": "km, km/s",
            "filas_usadas": int(len(t)),
            "instantes_unicos": int(len(self.t)),
            "dominio_rel_s": [self.t_min, self.t_max],
            "paso_max_s": max_paso,
            "dispersion_soluciones_max_km": float(max(disp)),
            "mjdref": float(self.ref.tt.mjd),
        }

    def _comprobar_dominio(self, t_rel: np.ndarray) -> np.ndarray:
        tt = np.atleast_1d(np.asarray(t_rel, dtype=float))
        if not np.all(np.isfinite(tt)):
            raise ErrorDominioOrbital("NON_FINITE_TIME")
        if np.any((tt < self.t_min) | (tt > self.t_max)):
            raise ErrorDominioOrbital(
                f"OUT_OF_ORBIT_DOMAIN: [{float(np.min(tt)):.3f}, {float(np.max(tt)):.3f}] "
                f"fuera de [{self.t_min:.3f}, {self.t_max:.3f}]"
            )
        return tt

    def posicion_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_dominio(np.asarray(t_rel, dtype=float))
        pos = np.asarray(self._hermite(tt), dtype=float)
        return validar_posicion_km(pos, regimen="LEO")

    def posicion_lineal_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_dominio(np.asarray(t_rel, dtype=float))
        pos = np.stack([np.interp(tt, self.t, col) for col in self.x.T], axis=-1)
        return validar_posicion_km(pos, regimen="LEO")

    def mjd_tt(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_dominio(np.asarray(t_rel, dtype=float))
        return float(self.ref.tt.mjd) + (self.met + tt) / 86400.0

    def utc_str(self, t_rel: float) -> str:
        u = (self.ref + TimeDelta(self.met + float(t_rel), format="sec")).utc
        u.precision = 6
        return u.isot + "Z"


class OrbitaSwiftSAO:
    """Interpolador orbital de Swift (PREFILTER en sao.fits.gz) sin extrapolación."""

    def __init__(
        self,
        origen: Path | str | bytes,
        s_met: float,
        utc_ref: str | None = None,
        max_paso_s: float = 20.0,
        nombre_archivo: str | None = None,
    ):
        self.nave = "SWIFT"
        self.regimen = "LEO"
        self.nombre_archivo = nombre_archivo or (Path(origen).name if not isinstance(origen, bytes) else "swift_sao.fits.gz")
        with abrir_fits_solo_lectura(origen) as hd:
            u = hd["PREFILTER"]
            h = u.header
            d = u.data
            self.ref = mjdref_desde_header(h, mision="SWIFT")
            self.met = float(s_met)
            self.utcfinit = float(h.get("UTCFINIT", 0.0))
            if utc_ref is not None:
                self.reloj = met_desde_utc(h, utc_ref, mision="SWIFT")
                self._utc0 = Time(self.reloj["utc"].replace("Z", ""), format="isot", scale="utc")
            else:
                utc_t = (self.ref + TimeDelta(self.met, format="sec")).utc
                utc_t.precision = 6
                self._utc0 = utc_t
                self.reloj = {
                    "utc": utc_t.isot + "Z",
                    "mjd_tt": float((self.ref + TimeDelta(self.met, format="sec")).tt.mjd),
                    "met_s": self.met,
                    "timesys": "TT",
                    "mjdref": float(self.ref.tt.mjd),
                }
            t_all = np.asarray(d["TIME"], dtype=float) - self.met
            p_all = np.asarray(d["POSITION"], dtype=float)
            ra_all = np.asarray(d["RA"], dtype=float) if "RA" in d.columns.names else None
            dec_all = np.asarray(d["DEC"], dtype=float) if "DEC" in d.columns.names else None
            saa_all = np.asarray(d["SAA"], dtype=int) if "SAA" in d.columns.names else None

        order = np.argsort(t_all)
        self.t = t_all[order]
        self.x = validar_posicion_km(p_all[order], regimen="LEO")
        self.ra = ra_all[order] if ra_all is not None else None
        self.dec = dec_all[order] if dec_all is not None else None
        self.saa = saa_all[order] if saa_all is not None else None
        self.t_min = float(self.t[0])
        self.t_max = float(self.t[-1])
        self.max_paso_s = float(max_paso_s)
        self.procedencia = {
            "archivo": self.nombre_archivo,
            "mision": "SWIFT",
            "hdu": "PREFILTER",
            "unidades": "km",
            "filas": int(len(self.t)),
            "dominio_rel_s": [self.t_min, self.t_max],
            "paso_mediano_s": float(np.median(np.diff(self.t))),
            "utcfinit_header_s": self.utcfinit,
            "mjdref": float(self.ref.tt.mjd),
        }

    def _comprobar_soporte(self, t_rel: np.ndarray) -> np.ndarray:
        tt = np.atleast_1d(np.asarray(t_rel, dtype=float))
        if not np.all(np.isfinite(tt)):
            raise ErrorDominioOrbital("NON_FINITE_TIME")
        if np.any((tt < self.t_min) | (tt > self.t_max)):
            raise ErrorDominioOrbital(
                f"OUT_OF_ORBIT_DOMAIN: [{float(np.min(tt)):.3f}, {float(np.max(tt)):.3f}] "
                f"fuera de [{self.t_min:.3f}, {self.t_max:.3f}]"
            )
        idx = np.searchsorted(self.t, tt, side="right") - 1
        idx = np.clip(idx, 0, len(self.t) - 2)
        gaps = self.t[idx + 1] - self.t[idx]
        if np.any(gaps > self.max_paso_s):
            raise ErrorDominioOrbital(f"SWIFT_SAO_GAP: max_gap={float(np.max(gaps)):.3f} s")
        return tt

    def posicion_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_soporte(np.asarray(t_rel, dtype=float))
        pos = np.stack([np.interp(tt, self.t, col) for col in self.x.T], axis=-1)
        return validar_posicion_km(pos, regimen="LEO")

    def posicion_lineal_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        return self.posicion_km(t_rel)

    def mjd_tt(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_soporte(np.asarray(t_rel, dtype=float))
        return float(self._utc0.tt.mjd) + tt / 86400.0

    def utc_str(self, t_rel: float) -> str:
        u = (self._utc0 + TimeDelta(float(t_rel), format="sec")).utc
        u.precision = 6
        return u.isot + "Z"


class OrbitaFermiTrigdat:
    """Lector de posición (EIC) y actitud (SCATTITD) de Fermi/GBM desde TRIGDAT sin leer tasas."""

    def __init__(self, origen: Path | str | bytes, nombre_archivo: str | None = None):
        self.nave = "FERMI"
        self.regimen = "LEO"
        self.nombre_archivo = nombre_archivo or (Path(origen).name if not isinstance(origen, bytes) else "trigdat.fit")
        with abrir_fits_solo_lectura(origen) as hd:
            ff = hd[0].header
            h = hd["TRIGRATE"].header
            d = hd["TRIGRATE"].data
            self.ref = mjdref_desde_header(h, mision="FERMI")
            self.met = float(h["TRIGTIME"])
            t_all = np.asarray(d["TIME"], dtype=float) - self.met
            # Se leen exclusivamente posición, cuaternión y reloj; jamás conteos/tasas.
            eic_raw = np.asarray(d["EIC"], dtype=float)
            q_raw = np.asarray(d["SCATTITD"], dtype=float)
            # Algunas filas pueden estar vacías o repetidas; mantener finitas y únicas.
            valid = np.all(np.isfinite(eic_raw), axis=1) & (np.linalg.norm(eic_raw, axis=1) > 1000.0)
            valid &= np.all(np.isfinite(q_raw), axis=1) & (np.linalg.norm(q_raw, axis=1) > 0.5)
            t_all = t_all[valid]
            eic_raw = eic_raw[valid]
            q_raw = q_raw[valid]
            self.ra_scx = float(ff["RA_SCX"])
            self.dec_scx = float(ff["DEC_SCX"])
            self.ra_scz = float(ff["RA_SCZ"])
            self.dec_scz = float(ff["DEC_SCZ"])

        if len(t_all) == 0:
            raise ErrorDominioOrbital("FERMI_TRIGDAT_NO_VALID_POSITIONS")

        _, uniq_idx = np.unique(t_all, return_index=True)
        self.t = t_all[uniq_idx]
        self.x = validar_posicion_km(eic_raw[uniq_idx], regimen="LEO")
        self.q = q_raw[uniq_idx]
        self.t_min = float(self.t[0])
        self.t_max = float(self.t[-1])

        # Validar orientación en la fila más cercana a t=0 frente a RA_SCX/Z.
        j0 = int(np.argmin(np.abs(self.t)))
        self.mat0 = Rotation.from_quat(self.q[j0]).as_matrix()
        err_axes = []
        for col_i, (ra_k, dec_k) in [(0, (self.ra_scx, self.dec_scx)), (2, (self.ra_scz, self.dec_scz))]:
            ar, dr = math.radians(ra_k), math.radians(dec_k)
            ref_v = np.array([math.cos(dr) * math.cos(ar), math.cos(dr) * math.sin(ar), math.sin(dr)])
            err_axes.append(math.degrees(math.acos(float(np.clip(np.dot(self.mat0[:, col_i], ref_v), -1.0, 1.0)))))
        self.error_marco_deg = float(max(err_axes))
        if self.error_marco_deg > 0.3:
            raise ErrorDominioEntrada(f"FERMI_FRAME_MISMATCH: {self.error_marco_deg:.3f} deg")

        utc_t = (self.ref + TimeDelta(self.met, format="sec")).utc
        utc_t.precision = 6
        self.reloj = {
            "utc": utc_t.isot + "Z",
            "mjd_tt": float((self.ref + TimeDelta(self.met, format="sec")).tt.mjd),
            "met_s": self.met,
            "timesys": "TT",
            "mjdref": float(self.ref.tt.mjd),
        }
        self.procedencia = {
            "archivo": self.nombre_archivo,
            "mision": "FERMI",
            "hdu": "TRIGRATE (solo EIC/SCATTITD/TIME)",
            "unidades": "km",
            "filas": int(len(self.t)),
            "dominio_rel_s": [self.t_min, self.t_max],
            "error_marco_deg": self.error_marco_deg,
            "mjdref": float(self.ref.tt.mjd),
        }

    def angulos_nai_deg(self, n_unit: np.ndarray) -> list[tuple[float, str]]:
        n_sc = self.mat0.T @ np.asarray(n_unit, dtype=float)
        res = []
        for nom, (az, cen) in zip(FERMI_NAI_NAMES, FERMI_NAI_NORMALS_AZ_ZEN):
            ar, dr = math.radians(az), math.radians(90.0 - cen)
            det_v = np.array([math.cos(dr) * math.cos(ar), math.cos(dr) * math.sin(ar), math.sin(dr)])
            ang = math.degrees(math.acos(float(np.clip(np.dot(det_v, n_sc), -1.0, 1.0))))
            res.append((ang, "n" + nom))
        return sorted(res)

    def posicion_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = np.atleast_1d(np.asarray(t_rel, dtype=float))
        if not np.all(np.isfinite(tt)):
            raise ErrorDominioOrbital("NON_FINITE_TIME")
        if len(self.t) == 1:
            if np.any(np.abs(tt - self.t[0]) > 2.0):
                raise ErrorDominioOrbital("FERMI_TRIGDAT_SINGLE_POS_OUT_OF_DOMAIN")
            pos = np.repeat(self.x, len(tt), axis=0)
            return validar_posicion_km(pos, regimen="LEO")
        if np.any((tt < self.t_min) | (tt > self.t_max)):
            raise ErrorDominioOrbital(
                f"OUT_OF_ORBIT_DOMAIN: [{float(np.min(tt)):.3f}, {float(np.max(tt)):.3f}] "
                f"fuera de [{self.t_min:.3f}, {self.t_max:.3f}]"
            )
        pos = np.stack([np.interp(tt, self.t, col) for col in self.x.T], axis=-1)
        return validar_posicion_km(pos, regimen="LEO")

    def posicion_lineal_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        return self.posicion_km(t_rel)

    def mjd_tt(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = np.atleast_1d(np.asarray(t_rel, dtype=float))
        return float(self.ref.tt.mjd) + (self.met + tt) / 86400.0

    def utc_str(self, t_rel: float) -> str:
        u = (self.ref + TimeDelta(self.met + float(t_rel), format="sec")).utc
        u.precision = 6
        return u.isot + "Z"


class OrbitaWindHAPI:
    """Interpolador orbital de Wind (CDAWeb WI_OR_PRE GCI_POS/GCI_VEL) sin extrapolación."""

    def __init__(self, csv_texto: str, utc_ref: str, max_paso_s: float = 601.0, nombre_archivo: str = "WI_OR_PRE.csv"):
        self.nave = "WIND"
        self.regimen = "L1"
        self.nombre_archivo = nombre_archivo
        self.ref_time = Time(str(utc_ref).replace("Z", ""), format="isot", scale="utc")
        rows = []
        for ln in csv_texto.splitlines():
            s = ln.strip()
            if not s or s.startswith("#"):
                continue
            partes = s.split(",")
            if len(partes) != 7:
                continue
            if not partes[0][:4].isdigit():
                continue
            ts = Time(partes[0].rstrip("Z"), format="isot", scale="utc")
            dt_s = float((ts - self.ref_time).sec)
            vals = [float(v) for v in partes[1:]]
            if not all(math.isfinite(v) for v in vals):
                raise ErrorDominioEntrada("WIND_NON_FINITE_ROW")
            rows.append([dt_s, *vals])

        if len(rows) < 4:
            raise ErrorDominioOrbital("WIND_INSUFFICIENT_ROWS")
        arr = np.asarray(rows, dtype=float)
        if not np.all(np.diff(arr[:, 0]) > 0):
            raise ErrorDominioOrbital("WIND_NON_MONOTONIC_TIME")
        max_dt = float(np.max(np.diff(arr[:, 0])))
        if max_dt > max_paso_s:
            raise ErrorDominioOrbital(f"WIND_ORBIT_GAP: max_dt={max_dt:.3f} s")

        self.t = arr[:, 0]
        self.x = validar_posicion_km(arr[:, 1:4], regimen="L1")
        self.v = arr[:, 4:7]
        self.t_min = float(self.t[0])
        self.t_max = float(self.t[-1])
        self._hermite = CubicHermiteSpline(self.t, self.x, self.v, extrapolate=False)
        self.reloj = {
            "utc": self.ref_time.isot + "Z",
            "mjd_tt": float(self.ref_time.tt.mjd),
            "timesys": "UTC->TT",
        }
        self.procedencia = {
            "archivo": self.nombre_archivo,
            "mision": "WIND",
            "fuente": "CDAWeb HAPI WI_OR_PRE (GCI_POS, GCI_VEL)",
            "unidades": "km, km/s",
            "filas": int(len(self.t)),
            "dominio_rel_s": [self.t_min, self.t_max],
            "paso_max_s": max_dt,
        }

    def _comprobar_dominio(self, t_rel: np.ndarray) -> np.ndarray:
        tt = np.atleast_1d(np.asarray(t_rel, dtype=float))
        if not np.all(np.isfinite(tt)):
            raise ErrorDominioOrbital("NON_FINITE_TIME")
        if np.any((tt < self.t_min) | (tt > self.t_max)):
            raise ErrorDominioOrbital(
                f"OUT_OF_ORBIT_DOMAIN: [{float(np.min(tt)):.3f}, {float(np.max(tt)):.3f}] "
                f"fuera de [{self.t_min:.3f}, {self.t_max:.3f}]"
            )
        return tt

    def posicion_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_dominio(np.asarray(t_rel, dtype=float))
        pos = np.asarray(self._hermite(tt), dtype=float)
        return validar_posicion_km(pos, regimen="L1")

    def posicion_lineal_km(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_dominio(np.asarray(t_rel, dtype=float))
        pos = np.stack([np.interp(tt, self.t, col) for col in self.x.T], axis=-1)
        return validar_posicion_km(pos, regimen="L1")

    def mjd_tt(self, t_rel: np.ndarray | float) -> np.ndarray:
        tt = self._comprobar_dominio(np.asarray(t_rel, dtype=float))
        return float(self.ref_time.tt.mjd) + tt / 86400.0

    def utc_str(self, t_rel: float) -> str:
        u = (self.ref_time + TimeDelta(float(t_rel), format="sec")).utc
        u.precision = 6
        return u.isot + "Z"


def evaluar_visibilidad_vector(
    at: Any,
    r_km: np.ndarray | list[float],
    n_unit: np.ndarray | list[float],
    mjd_tt: np.ndarray | float,
    regimen: str = "GENERAL",
    umbral_elv_deg: float = 5.0,
) -> dict[str, Any]:
    """Evalúa atEarthOccult y atEarthElev con doble comprobación geométrica independiente."""
    r = validar_posicion_km(r_km, regimen=regimen)
    n = np.asarray(n_unit, dtype=float)
    if n.ndim == 1:
        if n.shape != (3,) or not np.all(np.isfinite(n)):
            raise ErrorDominioEntrada("INVALID_DIRECTION_VECTOR")
        if abs(float(np.linalg.norm(n)) - 1.0) > 1.0e-6:
            raise ErrorDominioEntrada("NON_UNIT_DIRECTION_VECTOR")
    else:
        if n.shape[-1] != 3 or not np.all(np.isfinite(n)):
            raise ErrorDominioEntrada("INVALID_DIRECTION_ARRAY")
        if np.any(np.abs(np.linalg.norm(n, axis=-1) - 1.0) > 1.0e-6):
            raise ErrorDominioEntrada("NON_UNIT_DIRECTION_ARRAY")

    mjd_arr = np.atleast_1d(np.asarray(mjd_tt, dtype=float))
    if not np.all(np.isfinite(mjd_arr)):
        raise ErrorRelojMision("NON_FINITE_MJD_TT")

    sun = at.atSun(mjd_arr)
    f_occ, v_rad = at.atEarthOccult(r, n, sun)
    f_elv, e_rad = at.atEarthElev(r, n, sun)

    # Conversión radianes -> grados una sola vez.
    elv_deg = np.rad2deg(np.asarray(v_rad, dtype=float))
    elv3_deg = np.rad2deg(np.asarray(e_rad, dtype=float))
    f_occ = np.atleast_1d(np.asarray(f_occ, dtype=int))
    f_elv = np.atleast_1d(np.asarray(f_elv, dtype=int))
    elv_deg = np.atleast_1d(elv_deg)
    elv3_deg = np.atleast_2d(elv3_deg)

    if not np.all(np.isfinite(elv_deg)):
        raise ErrorAdaptadorAtFunctions("NON_FINITE_ELEVATION_RESULT")
    if not np.all(np.isin(f_occ, [0, 1, 2])):
        raise ErrorAdaptadorAtFunctions(f"INVALID_OCCULT_FLAG: {f_occ}")
    if not np.array_equal(f_occ, f_elv):
        raise ErrorAdaptadorAtFunctions("MISMATCH_FLAGS_OCCULT_VS_ELEV")
    if float(np.max(np.abs(elv3_deg[:, 0] - elv_deg))) >= 1.0e-8:
        raise ErrorAdaptadorAtFunctions("MISMATCH_ANGLE_OCCULT_VS_ELEV")

    indep_deg = np.atleast_1d(elevacion_geometrica_indep(r, n, R_EARTH_KM))
    max_diff = float(np.max(np.abs(elv_deg - indep_deg)))
    if max_diff >= 1.0e-8:
        raise ErrorAdaptadorAtFunctions(f"MISMATCH_ATFUNCTIONS_VS_INDEP: max_diff={max_diff:.3e} deg")

    interior = np.abs(elv_deg) > 1.0e-7
    if np.any((elv_deg[interior] < 0.0) != (f_occ[interior] != 0)):
        raise ErrorAdaptadorAtFunctions("SIGN_FLAG_INCONSISTENCY")

    elv_polar = np.atleast_1d(elevacion_geometrica_indep(r, n, R_POLAR_KM))
    elv_atm100 = np.atleast_1d(elevacion_geometrica_indep(r, n, R_ATM100_KM))
    vis_geo = (f_occ == 0) & (elv_deg > float(umbral_elv_deg))

    return {
        "elevacion_deg": elv_deg,
        "elevacion_componentes_deg": elv3_deg,
        "elevacion_geometrica_indep_deg": indep_deg,
        "elevacion_polar_6357_deg": elv_polar,
        "elevacion_atm100_6478_deg": elv_atm100,
        "flag_ocultacion": f_occ,
        "visibilidad_geometrica": vis_geo,
        "max_diff_indep_deg": max_diff,
    }


def evaluar_visibilidad_nave(
    at: Any,
    orbita: OrbitaSuzaku | OrbitaSwiftSAO | OrbitaFermiTrigdat | OrbitaWindHAPI,
    t_rel_s: float,
    ra_deg: float,
    dec_deg: float,
    *,
    umbral_elv_deg: float = 5.0,
    incertidumbre_pos_fuente_deg: float = 0.05,
    en_gti: bool | None = None,
    tiempo_cero_invalido: bool = False,
    fracexp: float | None = None,
    trn_quality_raw: int | None = None,
    angulos_detector: dict[str, float] | None = None,
) -> dict[str, Any]:
    """Contrato completo por nave, instante y dirección devolviendo geometría y abstención explícita."""
    if tiempo_cero_invalido:
        return {
            "nave": orbita.nave,
            "posicion_geocentrica_km": None,
            "radio_geocentrico_km": None,
            "procedencia_orbita": orbita.procedencia,
            "utc": None,
            "mjd_tt": None,
            "estado_reloj": "TIEMPO_CERO_INVALIDO",
            "elevacion_deg": None,
            "elevacion_componentes_deg": None,
            "elevacion_geometrica_indep_deg": None,
            "flag_ocultacion": None,
            "etiqueta_ocultacion": "SIN_DOMINIO_TEMPORAL",
            "incertidumbre_deg": None,
            "visibilidad_geometrica": False,
            "cobertura_valida": False,
            "calidad_instrumental": {
                "en_gti": False,
                "tiempo_cero_invalido": True,
                "fracexp": fracexp,
                "trn_quality_raw": trn_quality_raw,
                "trn_quality_nota": (
                    "En HEASoft 6.18/6.37.1 hxdtrn_gradeUtil asigna TRN_QUALITY=1 por defecto; "
                    "no sustituye GTI ni verificación orbital."
                ),
                "angulos_detector": angulos_detector,
            },
            "motivo_abstencion": "TIEMPO_CERO_FUERA_DE_GTI",
            "tiempo_comun_s": None,
        }

    n_unit = vector_fuente_j2000(at, ra_deg, dec_deg)
    r_km = orbita.posicion_km(t_rel_s)[0]
    r_lin = orbita.posicion_lineal_km(t_rel_s)[0]
    mjd_val = float(orbita.mjd_tt(t_rel_s)[0])
    utc_val = orbita.utc_str(t_rel_s)

    vis = evaluar_visibilidad_vector(
        at, r_km[None, :], n_unit, np.array([mjd_val]), regimen=orbita.regimen, umbral_elv_deg=umbral_elv_deg
    )
    elv_lin = float(elevacion_geometrica_indep(r_lin, n_unit, R_EARTH_KM))
    elv = float(vis["elevacion_deg"][0])
    flag = int(vis["flag_ocultacion"][0])
    elv_polar = float(vis["elevacion_polar_6357_deg"][0])
    elv_atm = float(vis["elevacion_atm100_6478_deg"][0])

    inc_orb = abs(elv - elv_lin)
    inc_ach = abs(elv_polar - elv)
    inc_atm = abs(elv - elv_atm)
    inc_total = math.sqrt(inc_orb**2 + inc_ach**2 + float(incertidumbre_pos_fuente_deg)**2)

    vis_geo = bool(vis["visibilidad_geometrica"][0])
    motivo = None
    if flag == 2:
        motivo = "OCULTACION_TERRESTRE_ILUMINADA"
    elif flag == 1:
        motivo = "OCULTACION_TERRESTRE_OSCURA"
    elif elv <= umbral_elv_deg:
        motivo = f"BAJO_UMBRAL_LIMBO_{umbral_elv_deg:.1f}_DEG"
    elif en_gti is False:
        motivo = "FUERA_DE_GTI"
    elif fracexp is not None and fracexp < 0.90:
        motivo = "BAJA_EXPOSICION_FRACEXP"

    cobertura_valida = bool(vis_geo and (en_gti is not False) and (fracexp is None or fracexp >= 0.90))
    t_utc_s = float(Time(utc_val.replace("Z", ""), format="isot", scale="utc").unix)
    t_comun = t_utc_s + float(np.dot(r_km, n_unit)) / C_KM_S

    return {
        "nave": orbita.nave,
        "posicion_geocentrica_km": r_km.tolist(),
        "radio_geocentrico_km": float(np.linalg.norm(r_km)),
        "procedencia_orbita": orbita.procedencia,
        "utc": utc_val,
        "mjd_tt": mjd_val,
        "estado_reloj": "OK_TT_VALIDADO",
        "elevacion_deg": elv,
        "elevacion_componentes_deg": vis["elevacion_componentes_deg"][0].tolist(),
        "elevacion_geometrica_indep_deg": float(vis["elevacion_geometrica_indep_deg"][0]),
        "flag_ocultacion": flag,
        "etiqueta_ocultacion": ETIQUETAS_OCULTACION[flag],
        "incertidumbre_deg": {
            "orbita_deg": inc_orb,
            "achatamiento_tierra_deg": inc_ach,
            "capa_100km_deg": inc_atm,
            "posicion_fuente_deg": float(incertidumbre_pos_fuente_deg),
            "total_conservadora_deg": inc_total,
        },
        "visibilidad_geometrica": vis_geo,
        "cobertura_valida": cobertura_valida,
        "calidad_instrumental": {
            "en_gti": en_gti,
            "tiempo_cero_invalido": False,
            "fracexp": fracexp,
            "trn_quality_raw": trn_quality_raw,
            "trn_quality_nota": (
                "TRN_QUALITY=1 no verifica ocultación terrestre en HEASoft 6.18/6.37.1."
                if trn_quality_raw is not None
                else None
            ),
            "angulos_detector": angulos_detector,
        },
        "motivo_abstencion": motivo,
        "tiempo_comun_s": t_comun,
    }


def retardo_propagacion_s(
    orb_A: Any,
    orb_B: Any,
    t_A_rel: float,
    n_unit: np.ndarray,
    resolver_movimiento: bool = True,
) -> dict[str, float]:
    """Calcula t_B - t_A = -((r_B - r_A)·n)/c del mismo frente plano."""
    n = np.asarray(n_unit, dtype=float)
    r_A = orb_A.posicion_km(t_A_rel)[0]
    utc_A = Time(orb_A.utc_str(t_A_rel).replace("Z", ""), format="isot", scale="utc")
    utc0_B = Time(orb_B.reloj["utc"].replace("Z", ""), format="isot", scale="utc")
    delta_0 = float((utc_A - utc0_B).sec)

    r_B0 = orb_B.posicion_km(delta_0)[0]
    tau_estatico = -float(np.dot(r_B0 - r_A, n)) / C_KM_S

    if not resolver_movimiento:
        return {
            "tau_B_menos_A_s": tau_estatico,
            "tau_estatico_s": tau_estatico,
            "diferencia_movimiento_s": 0.0,
            "base_km": float(np.linalg.norm(r_B0 - r_A)),
        }

    def residuo(dt_s: float) -> float:
        r_B = orb_B.posicion_km(delta_0 + dt_s)[0]
        return dt_s + float(np.dot(r_B - r_A, n)) / C_KM_S

    lo, hi = tau_estatico - 0.5, tau_estatico + 0.5
    tau_impl = float(brentq(residuo, lo, hi, xtol=1.0e-12))
    r_B_impl = orb_B.posicion_km(delta_0 + tau_impl)[0]
    return {
        "tau_B_menos_A_s": tau_impl,
        "tau_estatico_s": tau_estatico,
        "diferencia_movimiento_s": tau_impl - tau_estatico,
        "base_km": float(np.linalg.norm(r_B_impl - r_A)),
    }

# MaxwellLean

A Lean 4 + Mathlib formalisation of J. C. Maxwell's *A Dynamical Theory of the
Electromagnetic Field* (Phil. Trans. R. Soc. Lond. **155**, 1865, pp. 459–512), Part III,
with a bridge to the electromagnetism library of
[Physlib](https://github.com/leanprover-community/physlib).

**What is in it, in one paragraph.** All **twenty** of Maxwell's general equations, groups
**(A)–(H)**, are stated in his own component notation and letters. From them the library
machine-checks `div B = 0`, Faraday's law, Poynting's theorem, the wave equation, gauge
invariance and the equivalence of the corrected system with Heaviside's four equations. It
also proves that **the signs printed in (F) and (G) make the 1865 system inconsistent**: with
(G) as printed, free charge can never change (`Maxwell1865Full.charge_frozen`), and with (F) as
printed, Joule heating has the wrong sign (`MaxwellAF.poynting_joule`). Maxwell's own 1873
signs (*Treatise*, vol. 2, arts. 609 and 612) fix both. The corrected system is mapped onto
Physlib's Maxwell equations (`Maxwell1873.physlibMaxwell`). A side result is a no-go theorem
for the scalar field of "extended electrodynamics" (`lorenzScalar_eq_zero`).

No `sorry`, no new axioms: `#print axioms` on every main theorem shows only `propext`,
`Classical.choice`, `Quot.sound`. Two results take the Poincaré lemma on `ℝ × ℝ³` as an
explicit hypothesis (see [Modelling assumptions](#modelling-assumptions)).

**The signs were checked against the printed page.** The (F) and (G) signs are in the 1865
printing itself, not transcription errors: equation (F) is printed `P = −ρp` (and cyclic) and
equation (G) `e + df/dx + dg/dy + dh/dz = 0`, both on **p. 485**. Two independent scans of the
1865 printing (Wikimedia Commons and the Smithsonian Libraries copy) agree, and the 1890
*Scientific Papers* reprint repeats both. All twenty equations on Wikisource, from which the
Lean statements were first transcribed, match the print in every sign and term. The full
check, with page crops, is in [`docs/scans-1865/VERDICT.md`](docs/scans-1865/VERDICT.md).

## Status, novelty and prior work

* **Formal side.** As far as we know this is the first machine-checked formalisation of the
  1865 equations in Maxwell's own notation, and the first machine-checked proof that the
  printed (F)/(G) signs are inconsistent with the rest of the system. We have not done a
  systematic search of other proof assistants, so treat "first" as unverified.
* **Historical side: (G).** The wrong sign of the free charge in (G) is **not new**. J. W.
  Arthur, "The Evolution of Maxwell's Equations from 1862 to the Present Day", *IEEE Antennas
  and Propagation Magazine* 55(3), 2013, pp. 61–81, notes it explicitly, and the English
  Wikipedia article on the paper repeats the point, citing Arthur. P. Duhem (*Les théories
  électriques de J. Clerk Maxwell*, 1902) reads the `e` of (G) as a polarisation charge, for
  which the printed sign is correct. What this project adds for (G) is a Lean proof of the
  consequence (`charge_frozen`) and the sign census in `SignAssignments.lean`.
* **Historical side: (F).** We found **no prior source** that states that the printed sign of
  (F) is wrong: M. Longair's commentary (Phil. Trans. R. Soc. A 373:20140473, 2015) reproduces
  it without comment, and Wikipedia silently prints it with a plus sign. However, the standard
  histories by **Darrigol (2000), Buchwald (1985) and Siegel (1991)** were **not checked**, nor
  were several journal articles listed in `VERDICT.md` § 10. The observation may well be in
  one of them. Please tell us if you know a source.
* **Physics side.** None of the physics is new: div B = 0, Faraday, Poynting, the wave
  equation, gauge invariance and Heaviside's form are textbook results. The no-go theorem for
  the scalar mode formalises a known statement (the Lorenz scalar `C` is sourced only by
  violations of charge continuity) with its precise hypotheses.
* **Modelling.** The medium is homogeneous and isotropic (constant `μ`, `k`, `ρ`); Maxwell
  allows them to vary. See [Modelling assumptions](#modelling-assumptions).

## Maxwell's equations → Lean

Lean names are in namespace `Maxwell`. "Field" means a hypothesis field of the structure. For
`M : MaxwellAF`, `M.Hv = (α, β, γ)`, `M.D = (f, g, h)`, `M.J = (p, q, r)`,
`M.Jtot = (p', q', r')`, `M.E = (P, Q, R)`, `M.A = (F, G, H)`, `M.B = μ • M.Hv`.

| Group | Maxwell (1865, component form) | # | Lean (component) | Lean (vector form) | Status |
|---|---|---|---|---|---|
| (A) total currents | `p' = p + df/dt` (and cyclic) | 3 | `MaxwellAF.eqA_p/q/r` | `MaxwellAF.eqA_vec` | stated ✔ |
| (B) magnetic force | `μα = dH/dy − dG/dz` (and cyclic) | 3 | `Maxwell1865.eqB_α/β/γ` | `Maxwell1865.B_eq_curl_A` | stated ✔ |
| (C) currents | `dγ/dy − dβ/dz = 4π p'` (and cyclic) | 3 | `MaxwellAF.eqC_p/q/r` | `MaxwellAF.eqC_vec`, `ampere_maxwell` | stated ✔ |
| (D) electromotive force | `P = μ(γ dy/dt − β dz/dt) − dF/dt − dΨ/dx` (and cyclic) | 3 | `Maxwell1865.eqD_P/Q/R` | `Maxwell1865.E_eq`, `MaxwellAF.E_rest` | stated ✔ |
| (E) electric elasticity | `P = k f` (and cyclic) | 3 | `MaxwellAF.eqE_P/Q/R` | `MaxwellAF.eqE_vec` | stated ✔ |
| (F) electric resistance | `P = −ρ p` (and cyclic; sign as printed) | 3 | `MaxwellAF.eqF_P/Q/R` | `MaxwellAF.eqF_vec` | stated ✔ |
| (G) free electricity | `e + df/dx + dg/dy + dh/dz = 0` | 1 | `Maxwell1865Full.eqG` | `Maxwell1865Full.eqG_vec` | stated ✔ |
| (H) continuity | `de/dt + dp/dx + dq/dy + dr/dz = 0` | 1 | `Maxwell1865Full.eqH` | `Maxwell1865Full.eqH_vec` | stated ✔ |
| (G′) 1873 sign | `e = df/dx + dg/dy + dh/dz` | 1 | `Maxwell1873.eqG'` | `Maxwell1873.eqG'_vec` | stated ✔ |
| (H) in the 1873 system | as above | | `Maxwell1873.eqH` | `Maxwell1873.continuity` | **proved** ✔ |

Structures: `Maxwell1865` holds (B), (D). `MaxwellAF extends Maxwell1865` holds (A)–(F), 18
equations. `Maxwell1865Full extends MaxwellAF` adds (G), (H): all 20 equations with the 1865
signs. `Maxwell1873 extends MaxwellAF` adds (G′) and omits (H), which is then a theorem.

## Results

| Milestone | Theorem | File | Status |
|---|---|---|---|
| div B = 0 | `Maxwell1865.div_magneticInduction` | `Maxwell1865.lean` | ✔ |
| Faraday | `Maxwell1865.faraday`, `faraday_moving`, `faraday_components`, `MaxwellAF.faraday_H` | `Maxwell1865.lean`, `Maxwell1865Full.lean` | ✔ |
| 1. 1865 signs freeze the charge | `Maxwell1865Full.charge_frozen` | `Maxwell1865Full.lean` | ✔ |
| 1. 1873 sign ⇒ continuity | `Maxwell1873.continuity`, `Maxwell1873.eqH` | `Maxwell1865Full.lean` | ✔ |
| 1. Gauge invariance of (B), (D) | `curl_gauge`, `emf_gauge_invariant`, `emf_gauge_vector_only` | `Gauge.lean` | ✔ |
| 1. Gauge action on solutions | `Maxwell1865.gauge`, `MaxwellAF.gauge`, `Maxwell1865Full.gauge`, `Maxwell1873.gauge`, `Maxwell1873.gauge_fields` | `Gauge.lean` | ✔ |
| 2. Product rule | `pd_mul`, `div_cross`, `dt_dot_self` | `VectorIdentities.lean` | ✔ |
| 2. Poynting | `MaxwellAF.poynting` | `Maxwell1865Full.lean` | ✔ |
| 3. curl curl | `curl_curl` | `VectorIdentities.lean` | ✔ |
| 3. Wave equation | `MaxwellAF.wave_H` | `Maxwell1865Full.lean` | ✔ |
| 4. Corrected system ⇒ Heaviside | `Maxwell1873.heaviside`, `Maxwell1873.toFields_gauge` | `Heaviside.lean` | ✔ |
| 4. Heaviside ⇒ corrected system | `Maxwell1873.exists_of_heaviside` (Poincaré lemma as hypothesis) | `Heaviside.lean` | ✔ (conditional) |
| 4. Potentials unique modulo gauge | `Maxwell1873.potentials_unique_mod_gauge` (Poincaré lemma as hypothesis) | `Heaviside.lean` | ✔ (conditional) |
| 5. 32 sign assignments | `card_consistent`, `sign_dichotomy`, `signs1865_inconsistent`, `signs1873_consistent` | `SignAssignments.lean` | ✔ |
| 5. Sign of Joule heating under (F) | `MaxwellAF.poynting_joule` | `SignAssignments.lean` | ✔ |
| Side result: extended electrodynamics | `box_C_eq_continuity_anomaly`, `box_C_eq_zero_of_continuity` | `ExtendedElectrodynamics.lean` | ✔ |
| Side result: no scalar radiation from charge-conserving sources | `wave_eq_zero_of_zero_data`, `lorenzScalar_eq_zero`, `lorenzScalar_stays_zero`, `scalarEnergy_indefinite` | `ScalarNoGo.lean` | ✔ |
| Non-vacuity | `MaxwellAF.vacuum`, `Maxwell1865Full.vacuum`, `Maxwell1873.vacuum` | `Examples.lean` | ✔ |

### Main statements

```lean
-- 1865 signs: (A),(C),(G),(H) force div J = 0 and ∂e/∂t = 0
theorem Maxwell1865Full.charge_frozen (M : Maxwell1865Full)
    (hH : M.Hv.ContDiff 2) (hD : M.D.ContDiff 2) (hJ : M.J.ContDiff 1) :
    div M.J = 0 ∧ dt M.e = 0

-- 1873 sign e = div D: continuity (H) is a theorem
theorem Maxwell1873.continuity (M : Maxwell1873)
    (hH : M.Hv.ContDiff 2) (hD : M.D.ContDiff 2) (hJ : M.J.ContDiff 1) :
    dt M.e + div M.J = 0

-- gauge: A ↦ A + ∇χ, Ψ ↦ Ψ − ∂χ/∂t leaves (D) unchanged, for any conductor velocity v
theorem emf_gauge_invariant (hA : A.ContDiff 1) (hΨ : Differentiable ℝ Ψ)
    (hχ : ContDiff ℝ 2 χ) :
    cross v (curl (A + grad χ)) - dtV (A + grad χ) - grad (Ψ - dt χ)
      = cross v (curl A) - dtV A - grad Ψ

-- Poynting: ∂/∂t[μH²/8π + kD²/2] + (1/4π) div(E × H) = −E·J
theorem MaxwellAF.poynting (M : MaxwellAF) (hrest : M.v = 0) (hμ : M.μ ≠ 0) (hk : M.k ≠ 0) :
    dt ((M.μ / (8 * π)) • dot M.Hv M.Hv + (M.k / 2) • dot M.D M.D)
      + (1 / (4 * π)) • div (cross M.E M.Hv) = -dot M.E M.J

-- curl curl A = grad div A − ∇²A
theorem curl_curl (hA : A.ContDiff 2) : curl (curl A) = grad (div A) - lapV A

-- waves: ∇²H = (4πμ/k) ∂²H/∂t², speed √(k/4πμ)
theorem MaxwellAF.wave_H (M : MaxwellAF) (hrest : M.v = 0) (hμ : M.μ ≠ 0) (hk : M.k ≠ 0)
    (hA : M.A.ContDiff 3) (hΨ : ContDiff ℝ 3 M.Ψ) (hJ : M.J = 0) :
    lapV M.Hv = (4 * π * M.μ / M.k) • dtV (dtV M.Hv)

-- corrected system ⇒ Heaviside's four equations (+ constitutive (E), (F))
theorem Maxwell1873.heaviside (M : Maxwell1873) (hrest : M.v = 0) :
    M.toFields.Equations ∧ M.toFields.Constitutive
--   Equations := div (μH) = 0 ∧ curl E = −∂(μH)/∂t ∧ curl H = 4π(J + ∂D/∂t) ∧ div D = e

-- Heaviside ⇒ corrected system, given the Poincaré lemma
theorem Maxwell1873.exists_of_heaviside (hPd : PoincareDiv) (hPc : PoincareCurl)
    (S : HeavisideFields) (hS : S.Equations) (hc : S.Constitutive)
    (hH : S.Hv.ContDiff ∞) (hE : S.E.ContDiff ∞) :
    ∃ M : Maxwell1873, M.v = 0 ∧ M.toFields = S

-- potentials are unique modulo gauge
theorem Maxwell1873.potentials_unique_mod_gauge (hPc : PoincareCurl) (M M' : Maxwell1873)
    (hrest : M.v = 0) (hrest' : M'.v = 0) (hA : M.A.ContDiff ∞) (hA' : M'.A.ContDiff ∞)
    (hB : M'.B = M.B) (hE : M'.E = M.E) :
    ∃ χ, ContDiff ℝ ∞ χ ∧ M'.A = M.A + grad χ ∧ grad (M'.Ψ - (M.Ψ - dt χ)) = 0

-- signs: 16 of the 32 assignments to (A),(C),(F),(G),(H) are charge-consistent
theorem card_consistent :
    (Finset.univ.filter fun s : SignAssignment => s.Consistent).card = 16
-- with (F) as printed, the energy balance has Joule heating of the wrong sign
theorem MaxwellAF.poynting_joule (M : MaxwellAF) (hrest : M.v = 0) (hμ : M.μ ≠ 0) (hk : M.k ≠ 0) :
    dt (...same energy density...) + (1 / (4 * π)) • div (cross M.E M.Hv) = M.ρ • dot M.J M.J
```

### Findings

* **The 1865 charge equations are inconsistent with conduction.** With (G) as printed
  (`e + div D = 0`, p. 485), (A), (C), (G), (H) force `div J = 0` and `∂e/∂t = 0`: free charge can
  never change. With the Treatise sign `e = div D`, (H) follows from the rest.
* **Sign census.** Put a sign `σ = ±1` on the sign-sensitive term of (A), (C), (F), (G), (H).
  Then continuity holds iff `σG = σA σH`; otherwise the charge is frozen (`sign_dichotomy`).
  `σC` and `σF` play no part, and 16 of the 32 assignments are consistent. The printed
  1865 signs fail (`signs1865_inconsistent`) and the 1873 sign passes.
* **(F) as printed gives the wrong sign of Joule heating.** Combined with Poynting it gives
  `∂U/∂t + div S = +ρ J²`, so a current *creates* field energy when `ρ > 0`. The minus sign
  is in the printed paper (p. 485), and Maxwell's own gloss of (F) (p. 465) rules out reading
  `P` as a resisting force; elsewhere in the same paper (p. 469, p. 510) he writes Ohm's law
  with the plus sign. See `docs/scans-1865/VERDICT.md` §§ 4–7.
* **No sign convention rescues all twenty.** If every symbol may be reinterpreted up to a sign,
  the minimal conflicting sets are {A, E, F}, {A, C, D, F} and {A, G, H} (paper argument in
  `VERDICT.md` § 6; the Lean census covers the charge sector (A), (C), (F), (G), (H)).
* **The 1873 corrections fix both.** In the *Treatise* (1873), vol. 2, arts. 609 and 612,
  Maxwell writes conduction with the plus sign and `ρ = df/dx + dg/dy + dh/dz`. With these
  signs (`Maxwell1873`) continuity (H) becomes a theorem and the system is equivalent to
  Heaviside's equations.

### No-go theorem: charge-conserving sources do not radiate the scalar mode

In extended (gauge-free) electrodynamics the potentials obey `□φ = ρ/ε₀`, `□A = μ₀ J`
(`□ = ε₀μ₀ ∂²/∂t² − ∇²`) with no gauge condition, and the Lorenz scalar
`C = div A + ε₀μ₀ ∂φ/∂t` obeys `□C = μ₀ (∂ρ/∂t + div J)`. `ScalarNoGo.lean` proves that `C`
cannot be produced by a source that conserves charge:

```lean
-- bounded spatial support on bounded time intervals
def BoundedSpatialSupport (C : ScalarField) : Prop :=
  ∀ T : ℝ, ∃ K : Set Space, IsCompact K ∧ ∀ t x, |t| < T → x ∉ K → C (t, x) = 0

-- uniqueness for the homogeneous wave equation (energy method)
theorem wave_eq_zero_of_zero_data {k : ℝ} (hk : 0 < k) {C : ScalarField}
    (hC : ContDiff ℝ 2 C) (hbox : box k C = 0) (hsupp : BoundedSpatialSupport C)
    (t₀ : ℝ) (h0 : ∀ x, C (t₀, x) = 0) (h1 : ∀ x, dt C (t₀, x) = 0) : C = 0

-- the no-go theorem
theorem lorenzScalar_eq_zero {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) {A J : VectorField}
    {φ ρ : ScalarField} (hA : A.ContDiff 3) (hφ : ContDiff ℝ 3 φ)
    (hρ : Differentiable ℝ ρ) (hJ : J.ContDiff 1)
    (wave_φ : box (ε₀ * μ₀) φ = (1 / ε₀) • ρ) (wave_A : boxV (ε₀ * μ₀) A = μ₀ • J)
    (continuity : dt ρ + div J = 0)
    (hsupp : BoundedSpatialSupport (div A + (ε₀ * μ₀) • dt φ)) (t₀ : ℝ)
    (h0 : ∀ x, (div A + (ε₀ * μ₀) • dt φ) (t₀, x) = 0)
    (h1 : ∀ x, dt (div A + (ε₀ * μ₀) • dt φ) (t₀, x) = 0) :
    div A + (ε₀ * μ₀) • dt φ = 0

-- physical form: C vanished before t₀ (before the source was switched on) ⇒ C ≡ 0
theorem lorenzScalar_stays_zero ... (same hypotheses up to hsupp) (t₀ : ℝ)
    (hpast : ∀ t x, t < t₀ → (div A + (ε₀ * μ₀) • dt φ) (t, x) = 0) :
    div A + (ε₀ * μ₀) • dt φ = 0
```

**Proof.** Charge continuity gives `□C = 0` (`box_C_eq_zero_of_continuity`). For the energy
density `e = (k (∂C/∂t)² + |∇C|²)/2` the local identity
`∂e/∂t = (∂C/∂t) □C + div((∂C/∂t) ∇C)` holds (`dt_waveEnergy`). Integrating over `ℝ³`, the
divergence term drops out by Mathlib's integration by parts on a Haar-measured space (no
boundary terms, by compact support). Differentiating under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) then gives `dE/dt = 0`
(`hasDerivAt_waveEnergy_integral`). Zero Cauchy data give `E(t₀) = 0`, so `E ≡ 0`. As `e` is
continuous, nonnegative and compactly supported, `e ≡ 0`, so `∂C/∂t ≡ 0` (here `k > 0`), and
`C(t, x) = C(t₀, x) = 0`.

**Hypotheses.** `ε₀, μ₀ > 0`. Potentials `C³`, `ρ` differentiable, `J ∈ C¹`, so `C ∈ C²`.
Charge continuity at all times. `C` has bounded spatial support on every bounded time interval.
This is implied by support in one fixed compact set (`boundedSpatialSupport_of_fixed`), and
finite propagation speed gives it for compactly supported data and sources (that implication
is not formalised). Initial data: `C = ∂C/∂t = 0` at one instant, or `C = 0` at all times
before `t₀`.

**Meaning.** The scalar (longitudinal "C-wave") mode of extended electrodynamics is sourced
*only* by violations of charge continuity. Any ordinary antenna or circuit conserves charge, so
in extended electrodynamics itself it cannot radiate scalar waves: if `C` was zero before the
source was switched on, it stays zero forever. Claimed scalar-wave emission would require
`∂ρ/∂t + div J ≠ 0`, a break of charge conservation, and not just a new antenna design.

**Bonus: indefinite energy.** The theory comes from the Fermi Lagrangian
`L_Maxwell − C²/(2μ₀)` (up to a total divergence). Its scalar sector depends on the velocity
`φ̇`, and its Noether/Legendre energy density `φ̇ ∂L/∂φ̇ − L` equals
`−C²/(2μ₀) + C div A/μ₀` (`scalarEnergy_eq`). This takes both signs
(`scalarEnergy_indefinite`): a pure time-like mode (`div A = 0`) carries energy `−C²/(2μ₀) < 0`.
So the scalar mode would be a negative-energy (ghost-like) degree of freedom. That is one more
reason the no-go result matters.

**Not formalised.** (1) The finite-propagation-speed (domain of dependence) theorem, which
would derive `BoundedSpatialSupport C` from compactly supported Cauchy data and sources
instead of assuming it. (2) Decay versions (hypothesis set (b): integrable, non-compactly
supported fields). (3) The bonus is a pointwise statement about the quadratic form at one
point, not about the functional on field configurations.

## Bridge to Physlib

`MaxwellLean/PhyslibBridge.lean` imports the official Physlib and proves that our
formalisation agrees with Physlib's Maxwell equations (`Physlib/Electromagnetism`). No `sorry`,
no new axioms (`propext`, `Classical.choice`, `Quot.sound` only).

**How Physlib states Maxwell's equations.** `Time` and `Space` (= `Space 3`) are structures
around `ℝ` and `Fin 3 → ℝ`. Fields are `Time → Space → EuclideanSpace ℝ (Fin 3)`, derived
from an `ElectromagneticPotential 3` (a map `SpaceTime 3 → Lorentz.Vector 3`, coordinates
`x⁰ = ct`): `E = −∇φ − ∂ₜA`, `B = ∇ ⨯ A`. Sources are a `LorentzCurrentDensity 3` with
`ρ = J⁰/c`. Units are SI, via `𝓕 : FreeSpace` (`ε₀, μ₀ > 0`, `c = 1/√(ε₀μ₀)`). Operators:
`∂[i]` (`fderiv` along `Space.basis i`), `∇`, `∇ ⬝`, `∇ ⨯`, `∂ₜ` (`fderiv … 1` on `Time`).
`ThreeDimension/MaxwellEquations.lean` proves `gaussLawMagnetic` and `faradayLaw` for any
smooth potential. `gaussLawElectric` and `ampereLaw` follow from `IsExtrema 𝓕 V J₄`, the
Euler–Lagrange condition of the electromagnetic Lagrangian.

**Conventions (units lemma `heaviside_iff_SI`).** Maxwell's units carry `4π` in (C) and
`E = kD`. The dictionary is

| Maxwell (ours) | Physlib (SI) |
|---|---|
| `1/k` | `ε₀` |
| `4πμ` | `μ₀` |
| `E = (P, Q, R)` | `E` |
| `B = μ(α, β, γ)` | `B` |
| `H / 4π` | `H_SI = B/μ₀` |
| `D = (f, g, h)` | `D_SI = ε₀E` |
| `e` | `ρ` (charge density) |
| `J = (p, q, r)` (conduction) | `J` |
| `Ψ`, `A = (F, G, H)` | `φ`, `A` (`toEMPotential`) |
| `(c e, J)` | `J^μ` (`toLorentzCurrent`) |
| `χ` (gauge) | `−χ` on `SpaceTime` (`toGaugeFn`) |

The coordinate map is `pt t x = (t.val, x 0, x 1, x 2)`, a continuous linear equivalence
`ptCLE : Time × Space ≃L[ℝ] ℝ × ℝ × ℝ × ℝ`. `toP`/`toPV` transport our scalar/vector fields to
Physlib's; `ofP`/`ofPV` transport them back.

**Operators agree** (for differentiable / `C¹` fields): `deriv_toP` (`∂[0,1,2] ↔ dx, dy, dz`),
`dt_toP` (`∂ₜ ↔ dt`), `grad_toP`, `div_toPV`, `curl_toPV`, `dtV_toPV`.

**Main statements.**

```lean
-- Physlib's four equations, verbatim the conclusions of gaussLawElectric, gaussLawMagnetic,
-- ampereLaw, faradayLaw, for arbitrary fields
def PhyslibMaxwell (𝓕 : FreeSpace) (E B : Time → Space → EuclideanSpace ℝ (Fin 3))
    (ρ : Time → Space → ℝ) (J : Time → Space → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t x, (∇ ⬝ E t) x = ρ t x / 𝓕.ε₀ ∧ (∇ ⬝ B t) x = 0 ∧
    (∇ ⨯ B t) x = 𝓕.μ₀ • J t x + 𝓕.μ₀ • 𝓕.ε₀ • ∂ₜ (fun t => E t x) t ∧
    (∇ ⨯ E t) x = -∂ₜ (fun t => B t x) t

-- main bridge: corrected Maxwell system at rest ⇒ Physlib's Maxwell equations
theorem Maxwell1873.physlibMaxwell (M : Maxwell1873) (hrest : M.v = 0)
    (hμ : 0 < M.μ) (hk : 0 < M.k) :
    PhyslibMaxwell (freeSpace M.μ M.k hμ hk) (toPV M.E) (toPV M.B) (toP M.e) (toPV M.J)

-- iff: Heaviside's equations in Maxwell's units ⇔ Physlib's equations
theorem heaviside_iff_physlibMaxwell (S : HeavisideFields) (hμ : 0 < S.μ) (hk : 0 < S.k)
    (hEk : S.E = S.k • S.D) (hH : S.Hv.ContDiff 1) (hE : S.E.ContDiff 1) :
    S.Equations ↔ PhyslibMaxwell (freeSpace S.μ S.k hμ hk) (toPV S.E) (toPV (S.μ • S.Hv))
      (toP S.e) (toPV S.J)

-- converse for Physlib-native fields
theorem heaviside_of_physlibMaxwell (𝓕 : FreeSpace) (r : ℝ) (hE : ContDiff ℝ 1 ↿E)
    (hB : ContDiff ℝ 1 ↿B) (h : PhyslibMaxwell 𝓕 E B ρ J) :
    (ofPhyslib 𝓕 r E B ρ J).Equations ∧
      (ofPhyslib 𝓕 r E B ρ J).E = (ofPhyslib 𝓕 r E B ρ J).k • (ofPhyslib 𝓕 r E B ρ J).D

-- units: Maxwell's units ⇔ SI (our operators), ε₀ = 1/k, μ₀ = 4πμ
theorem heaviside_iff_SI (S : HeavisideFields) (hμ : S.μ ≠ 0) (hk : S.k ≠ 0)
    (hEk : S.E = S.k • S.D) (hH : S.Hv.ContDiff 1) (hE : S.E.ContDiff 1) :
    S.Equations ↔ SIEquations S.k⁻¹ (4 * π * S.μ) S.E (S.μ • S.Hv) S.e S.J

-- strong form: Maxwell's potentials extremise Physlib's Lagrangian, and Physlib's E, B of
-- those potentials are Maxwell's E, B
theorem Maxwell1873.isExtrema (M : Maxwell1873) (hrest : M.v = 0) (hμ : 0 < M.μ)
    (hk : 0 < M.k) (hA : M.A.ContDiff ∞) (hΨ : ContDiff ℝ ∞ M.Ψ) (he : ContDiff ℝ ∞ M.e)
    (hJ : M.J.ContDiff ∞) :
    IsExtrema 𝓕 (toEMPotential 𝓕.c M.Ψ M.A) (toLorentzCurrent 𝓕.c M.e M.J) ∧
      (toEMPotential 𝓕.c M.Ψ M.A).electricField 𝓕.c = toPV M.E ∧
      (toEMPotential 𝓕.c M.Ψ M.A).magneticField 𝓕.c = toPV M.B
--   where 𝓕 = freeSpace M.μ M.k hμ hk
```

**Cross-checks** (our results re-derived from Physlib's theorems):

* `Maxwell1865.divB_faraday_of_physlib`: `div B = 0` and `curl E = −∂B/∂t` for smooth
  potentials at rest, from Physlib's `gaussLawMagnetic` and `faradayLaw`.
* `gaugeTransform_toEMPotential`: Physlib's `gaugeTransform (toGaugeFn c χ)` of our
  four-potential is the four-potential of `(Ψ − ∂χ/∂t; A + ∇χ)`.
* `gauge_invariance_of_physlib`: our gauge invariance of `E` and `B`, from Physlib's
  `toFieldStrength_gaugeTransform`.
* In the other direction, `Maxwell1873.isExtrema` feeds our solutions into Physlib's
  `gaussLawElectric` and `ampereLaw`.

**What is not bridged, and why.**

* **Constitutive relation (F), `E = −ρJ`** (Ohm's law, with Maxwell's sign) and the specific
  resistance `ρ`. Physlib's free-space theory has no conductivity, so (F) is dropped going to
  Physlib. Coming back, `ofPhyslib` takes the resistance `r` as a free parameter and (F) is
  not concluded.
* **Media.** Physlib needs `ε₀, μ₀ > 0` and has no material media. The bridge therefore needs
  `μ, k > 0` and reads Maxwell's homogeneous medium as a "free space" with `ε₀ = 1/k`,
  `μ₀ = 4πμ`.
* **Moving conductors** (`v ≠ 0` in (D)). Physlib's `E` is `−∇φ − ∂ₜA`, with no `v × B` term.
  The bridge assumes the medium is at rest.
* **The 1865 signs.** `Maxwell1865Full` (with (G) as printed) is not mapped: its charge
  sector contradicts Gauss's law for `e ≠ 0` (see `charge_frozen`). Only the 1873-sign
  system `Maxwell1873` is bridged.
* **Converse to the potentials.** `heaviside_of_physlibMaxwell` returns Heaviside's equations.
  Going all the way back to a `Maxwell1873` still uses `exists_of_heaviside` (Poincaré lemma
  as a hypothesis) or the `(F)` relation, which Physlib does not provide.
* **Regularity.** Physlib's `IsExtrema` lemmas need `C^∞` potentials and currents, so
  `Maxwell1873.isExtrema` assumes `A, Ψ, e, J ∈ C^∞`. The 3D bridge needs only what our
  structures already give (`E, H ∈ C¹` at rest with `μ, k ≠ 0`).

## Modelling assumptions

* **Space-time.** Fields are functions of `(t, x, y, z) : ℝ × ℝ × ℝ × ℝ`. Every partial derivative,
  including `d/dt`, is `fderiv ℝ f p e` along a coordinate unit vector (`pd`, `dt dx dy dz`).
* **Constants.** `μ` (magnetic induction), `k` (electric elasticity) and `ρ` (specific
  resistance) are real constants: a homogeneous, isotropic medium. Maxwell allows them to vary.
* **Units and letters.** These are Maxwell's: `B = μH`, `E = kD` (so `k = 4π/ε` in Gaussian
  terms), `4π` in (C). `ρ` is resistance, not charge density. The free charge density is `e`.
* **Regularity** (Maxwell assumes it tacitly). In the structures, `F, G, H, Ψ` are `C²`. The
  theorems add what they need:
  * charge sector: `H, D ∈ C²`, `J ∈ C¹`;
  * Poynting: `μ ≠ 0`, `k ≠ 0`, at rest (then `H, E, D ∈ C¹` follow);
  * wave equation: `A, Ψ ∈ C³`;
  * Heaviside converse and gauge uniqueness: `C^∞` fields and potentials.
* **Medium at rest.** Poynting, the wave equation and the Heaviside equivalence assume a
  medium at rest, `v = (dx/dt, dy/dt, dz/dt) = 0`. `faraday_moving` and the gauge
  invariance of (D) hold for any velocity field.
* **No conduction** (`J = 0`) for the wave equation.
* **Poincaré lemma (explicit hypotheses).** `PoincareDiv` says smooth divergence-free fields are curls of
  smooth fields; `PoincareCurl` says smooth curl-free fields are gradients of smooth
  functions. Both are true on `ℝ × ℝ³` (the homotopy formula, with `t` as a smooth parameter)
  but are not in Mathlib. They are used only in `exists_of_heaviside` and
  `potentials_unique_mod_gauge`.
* **Non-vacuity.** `Examples.lean` shows that the field-free state satisfies every
  structure, including `μ = k = 1`, `v = 0`.

## Files

| File | Contents |
|---|---|
| `MaxwellLean/Calculus.lean` | Space-time, partial derivatives `pd`, linearity, symmetry of mixed partials (`pd_comm`). |
| `MaxwellLean/VectorCalculus.lean` | Vector fields, `curl div grad cross dtV`; `div_curl`, `curl_grad`, `curl_dtV`. |
| `MaxwellLean/VectorIdentities.lean` | Linearity, product rule `pd_mul`, `dot`, `div_cross`, `dt_dot_self`, `lap`, `curl_curl`. |
| `MaxwellLean/Maxwell1865.lean` | (B), (D); `div B = 0`, Faraday. |
| `MaxwellLean/Maxwell1865Full.lean` | (A)–(H): `MaxwellAF`, `Maxwell1865Full`, `Maxwell1873`; charge sector, Poynting, waves. |
| `MaxwellLean/Gauge.lean` | Gauge invariance; gauge action on all solution structures. |
| `MaxwellLean/Heaviside.lean` | Equivalence with Heaviside's equations; uniqueness modulo gauge. |
| `MaxwellLean/SignAssignments.lean` | The 32 sign assignments; Joule-heating sign. |
| `MaxwellLean/ExtendedElectrodynamics.lean` | `□C = μ₀(∂ρ/∂t + div J)` for gauge-free potentials (modern SI side result). |
| `MaxwellLean/ScalarNoGo.lean` | Energy method for `□C = 0`; no-go theorem: charge-conserving sources leave `C ≡ 0`; indefinite scalar energy. |
| `MaxwellLean/Examples.lean` | Field-free models (non-vacuity). |
| `MaxwellLean/PhyslibBridge.lean` | Bridge to Physlib: coordinates, operator agreement, units, Maxwell ⇔ Physlib, `IsExtrema`, cross-checks. |
| `docs/scans-1865/` | Sign check of (A)–(H) against page scans of the 1865 printing (`VERDICT.md`) and the public-domain page crops it cites. |
| `scripts/check-no-sorry.py` | CI check: no `sorry`/`admit` outside comments. |
| `scripts/link-physlib-packages.sh` | Optional: reuse a local Physlib build. |

## Building

Versions (pinned):

| Component | Version |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`) |
| Physlib | commit [`3a61c790632fbb863b1a9a0f42cb9ff83a46af4f`](https://github.com/leanprover-community/physlib/commit/3a61c790632fbb863b1a9a0f42cb9ff83a46af4f) (git dependency in `lakefile.toml`) |
| Mathlib | `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), transitively from Physlib's manifest |

Mathlib and its dependencies come transitively from Physlib, so there is exactly one Mathlib.

```sh
# 1. Install elan (the Lean toolchain manager), see https://github.com/leanprover/elan
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

# 2. Fetch dependencies and the prebuilt Mathlib cache, then build
git clone <this repository> && cd <repository directory>
lake exe cache get
lake build
```

`lake exe cache get` downloads prebuilt Mathlib files. Physlib has no such cache here, so the
first build compiles the Physlib modules that `PhyslibBridge.lean` imports; this takes a
while. Only `MaxwellLean/PhyslibBridge.lean` needs Physlib; everything else needs only Mathlib.

**Optional local speed-up.** If you already have a built Physlib checkout at the pinned commit
(origin `https://github.com/leanprover-community/physlib`), you can reuse it instead of
downloading and compiling again:

```sh
PHYSLIB=/path/to/physlib scripts/link-physlib-packages.sh   # symlinks into .lake/packages
lake build
```

The script refuses a checkout at a different commit or with a different origin URL. It is not
needed for a normal build.

**Checks.** CI (`.github/workflows/build.yml`) runs `lake exe cache get` and `lake build` with
[`leanprover/lean-action`](https://github.com/leanprover/lean-action), and
`scripts/check-no-sorry.py`, which fails if `sorry` or `admit` appears in the library source
outside comments.

## Licence

The Lean code and documentation are released under the **Apache License 2.0** (see
[`LICENSE`](LICENSE)), the licence of Mathlib and Physlib. The page images in
`docs/scans-1865/` are crops of public-domain 19th-century printings and are not covered by
that licence; their sources and copyright status are listed in [`NOTICE`](NOTICE) and in
`docs/scans-1865/VERDICT.md` § 12.

## Citation

If you use this work, please cite the repository and Maxwell's paper:

```bibtex
@misc{maxwelllean2026,
  title  = {{MaxwellLean}: a {Lean} 4 formalisation of {Maxwell's} 1865 equations},
  author = {{The MaxwellLean authors}},
  year   = {2026},
  note   = {Lean 4 / Mathlib / Physlib formalisation},
  url    = {<repository URL>}
}

@article{maxwell1865,
  author  = {Maxwell, James Clerk},
  title   = {A Dynamical Theory of the Electromagnetic Field},
  journal = {Philosophical Transactions of the Royal Society of London},
  volume  = {155},
  pages   = {459--512},
  year    = {1865},
  doi     = {10.1098/rstl.1865.0008}
}
```

For the (G) sign please also cite Arthur (2013), above.

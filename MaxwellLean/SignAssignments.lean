import MaxwellLean.Heaviside

/-!
# Which sign conventions are consistent?

We put a sign `σ = ±1` in front of the sign-sensitive term of each of five equations:

* (A) `J_total = J + σA ∂D/∂t`
* (C) `curl H = σC 4π J_total`
* (F) `E = σF ρ J` (1865 as printed: `σF = −1`)
* (G) `e = σG div D` (1865 as printed, `e + div D = 0`: `σG = −1`; Treatise 1873: `σG = +1`)
* (H) `∂e/∂t + σH div J = 0` (1865: `σH = +1`)

**Charge sector.** (`sign_dichotomy`) With `C²` fields, (A), (C), (G) imply (H) exactly when
`σG = σA σH`; otherwise (A), (C), (G), (H) together force `div J = 0` and `∂e/∂t = 0`
(free charge frozen). The signs `σC`, `σF` play no role. Of the 32 assignments, 16 are
charge-consistent (`card_consistent`); the printed 1865 assignment is not one of them, the 1873
assignment is.

**Energy.** (`MaxwellAF.poynting_joule`) The sign of (F) decides the sign of Joule heating:
with (F) as printed (`P = −ρp`) the energy balance reads
`∂U/∂t + div S = +ρ J²`, so for `ρ > 0` a current *creates* field energy. Ohm's law with the
dissipative sign would be `E = +ρ J`.
-/

noncomputable section

namespace Maxwell

open Real

/-- A sign assignment for (A), (C), (F), (G), (H) (indices 0–4); `true` means `+1`. -/
abbrev SignAssignment := Fin 5 → Bool

/-- `true ↦ 1`, `false ↦ −1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> norm_num [sgn]

/-- Charge-sector consistency: `σG = σA σH` (as a Boolean test). -/
def SignAssignment.Consistent (s : SignAssignment) : Prop := s 3 = (s 0 == s 4)

instance (s : SignAssignment) : Decidable s.Consistent := by
  unfold SignAssignment.Consistent; infer_instance

lemma consistent_iff (s : SignAssignment) :
    s.Consistent ↔ sgn (s 3) = sgn (s 0) * sgn (s 4) := by
  unfold SignAssignment.Consistent
  cases s 0 <;> cases s 3 <;> cases s 4 <;> norm_num [sgn]

/-- **16 of the 32 sign assignments are charge-consistent.** -/
theorem card_consistent :
    (Finset.univ.filter fun s : SignAssignment => s.Consistent).card = 16 := by decide

/-- The 1865 signs as printed: (A) `+`, (C) `+`, (F) `−`, (G) `e + div D = 0` i.e. `−`, (H) `+`. -/
def signs1865 : SignAssignment := ![true, true, false, false, true]
/-- The 1873 (Treatise) charge sign `e = div D`, other signs as in 1865. -/
def signs1873 : SignAssignment := ![true, true, false, true, true]

theorem signs1865_inconsistent : ¬ signs1865.Consistent := by decide
theorem signs1873_consistent : signs1873.Consistent := by decide

/-- **Sign dichotomy for the charge sector.** For any sign assignment and `C²` magnetic force
`H`, displacement `D`, `C¹` current `J`, with signed (A), (C), (G):
if `σG = σA σH`, the signed continuity equation (H) is a theorem; otherwise imposing (H) as
well freezes the charge: `div J = 0` and `∂e/∂t = 0`. -/
theorem sign_dichotomy (s : SignAssignment) {Hf D J Jtot : VectorField} {e : ScalarField}
    (hH : Hf.ContDiff 2) (hD : D.ContDiff 2) (hJ : J.ContDiff 1)
    (eqA : Jtot = J + sgn (s 0) • dtV D) (eqC : curl Hf = (sgn (s 1) * (4 * π)) • Jtot)
    (eqG : e = sgn (s 3) • div D) :
    (s.Consistent → dt e + sgn (s 4) • div J = 0) ∧
      (¬ s.Consistent → dt e + sgn (s 4) • div J = 0 → div J = 0 ∧ dt e = 0) := by
  have hdtD := dtV_contDiff hD
  have hsD : (sgn (s 0) • dtV D).ContDiff 1 := hdtD.smul _
  have h1 : div (curl Hf) = 0 := div_curl hH
  rw [eqC, eqA, div_smul _ (hJ.add hsD), div_add hJ hsD, div_smul _ hdtD, div_dtV hD] at h1
  have hc : sgn (s 1) * (4 * π) ≠ 0 := mul_ne_zero (sgn_ne_zero _) (by positivity)
  have hdivD : Differentiable ℝ (div D) :=
    ((differentiable_pd hD.1 eX).add (differentiable_pd hD.2.1 eY)).add
      (differentiable_pd hD.2.2 eZ)
  have hdte : dt e = sgn (s 3) • dt (div D) := by
    rw [eqG]; exact pd_const_smul _ hdivD
  have key : ∀ X, div J X + sgn (s 0) * dt (div D) X = 0 := fun X => by
    have := congrFun h1 X
    simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  have dte : ∀ X, dt e X = sgn (s 3) * dt (div D) X := fun X => by
    rw [hdte]; rfl
  refine ⟨fun hcons => ?_, fun hcons hH' => ?_⟩
  · rw [consistent_iff] at hcons
    funext X
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [dte X]
    linear_combination sgn (s 4) * key X + dt (div D) X * hcons
  · rw [consistent_iff] at hcons
    have hb : ∀ X, dt (div D) X = 0 := fun X => by
      have h2 := congrFun hH' X
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      rw [dte X] at h2
      have : (sgn (s 3) - sgn (s 0) * sgn (s 4)) * dt (div D) X = 0 := by
        linear_combination h2 - sgn (s 4) * key X
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hcons)
    constructor <;> funext X
    · have := key X; rw [hb X] at this; simpa using this
    · rw [dte X, hb X, mul_zero]; rfl

namespace MaxwellAF

/-- **Joule heating has the wrong sign with (F) as printed.** Combining Poynting's theorem
with (F) `E = −ρ J`: `∂U/∂t + (1/4π) div (E × H) = ρ J · J`. -/
theorem poynting_joule (M : MaxwellAF) (hrest : M.v = 0) (hμ : M.μ ≠ 0) (hk : M.k ≠ 0) :
    dt ((M.μ / (8 * π)) • dot M.Hv M.Hv + (M.k / 2) • dot M.D M.D)
      + (1 / (4 * π)) • div (cross M.E M.Hv) = M.ρ • dot M.J M.J := by
  rw [M.poynting hrest hμ hk, M.eqF_vec]
  funext X
  simp only [dot, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    VectorField.smul_x, VectorField.smul_y, VectorField.smul_z]
  ring

end MaxwellAF

end Maxwell

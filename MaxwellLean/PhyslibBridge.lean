import MaxwellLean.Heaviside
import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
import Physlib.Electromagnetism.Kinematics.GaugeTransformation

/-!
# Bridge to Physlib's Maxwell equations

Physlib (commit `3a61c790`, `Physlib/Electromagnetism`) states Maxwell's equations as follows.

* **Space and time.** `Time` is a structure around `val : ℝ`; `Space = Space 3` a structure
  around `val : Fin 3 → ℝ` (an inner product space with orthonormal `Space.basis`).
  `SpaceTime 3 = Lorentz.Vector 3`, with coordinates `x⁰ = c t`, identified with `Time × Space`
  by `SpaceTime.toTimeAndSpace c`.
* **Fields.** `ElectricField = MagneticField = Time → Space → EuclideanSpace ℝ (Fin 3)`.
  Fields are not primitive: they come from an `ElectromagneticPotential 3` (a map
  `SpaceTime 3 → Lorentz.Vector 3`, `A^μ`), with `scalarPotential c = c A⁰`,
  `vectorPotential c = Aⁱ`, `electricField c = −∇φ − ∂ₜA`, `magneticField c = ∇ ⨯ A`.
  Sources are a `LorentzCurrentDensity 3` (`J^μ`), with `chargeDensity c = J⁰ / c` and
  `currentDensity c = Jⁱ`.
* **Units.** SI: `𝓕 : FreeSpace` carries `ε₀ > 0`, `μ₀ > 0`, and `𝓕.c = 1/√(ε₀μ₀)`.
* **Operators.** `Space.deriv i f x = fderiv ℝ f x (basis i)` (`∂[i]`),
  `Space.grad` (`∇`), `Space.div` (`∇ ⬝`), `Space.curl` (`∇ ⨯`), and
  `Time.deriv f t = fderiv ℝ f t 1` (`∂ₜ`).
* **Equations** (`ThreeDimension/MaxwellEquations.lean`), for smooth `V`, `J₄`:
  `gaussLawElectric : IsExtrema 𝓕 V J₄ → (∇ ⬝ E t) x = ρ t x / ε₀`,
  `gaussLawMagnetic : (∇ ⬝ B t) x = 0`,
  `ampereLaw : IsExtrema 𝓕 V J₄ → (∇ ⨯ B t) x = μ₀ • J t x + μ₀ • ε₀ • ∂ₜ (E · x) t`,
  `faradayLaw : (∇ ⨯ E t) x = −∂ₜ (B · x) t`.
  The homogeneous pair holds for any smooth potential; the inhomogeneous pair is the
  Euler–Lagrange condition `IsExtrema` (variational derivative of the Lagrangian vanishes),
  shown equivalent to Gauss + Ampère by `isExtrema_iff_gauss_ampere_magneticFieldMatrix`.

## This file

* Coordinates: `pt t x = (t, x₀, x₁, x₂)` (`ptCLE : Time × Space ≃L[ℝ] ℝ⁴`), transport
  `toP`/`toPV` of our scalar/vector fields to Physlib's and back (`ofP`/`ofPV`).
* Operators agree: `deriv_toP`, `dt_toP`, `grad_toP`, `div_toPV`, `curl_toPV`, `dtV_toPV`.
* `PhyslibMaxwell 𝓕 E B ρ J`: the four Physlib equations for arbitrary fields;
  `physlibMaxwell_iff_SI`: they are our `SIEquations` after transport.
* Units: `heaviside_iff_SI` (Maxwell's units with `4π` ↔ SI, `ε₀ = 1/k`, `μ₀ = 4πμ`).
* Main results: `Maxwell1873.physlibMaxwell`, `heaviside_iff_physlibMaxwell`,
  `heaviside_of_physlibMaxwell` (converse), `Maxwell1873.isExtrema` (Physlib's Lagrangian
  extremum condition, with Physlib's `E`, `B` of our potentials equal to ours).
* Cross-checks against Physlib's own theorems: `Maxwell1865.divB_faraday_of_physlib`
  (from `gaussLawMagnetic`, `faradayLaw`), `gaugeTransform_toEMPotential` and
  `gauge_invariance_of_physlib` (from `toFieldStrength_gaugeTransform`).
-/

noncomputable section

namespace Maxwell

open Electromagnetism
open Real
open scoped Time Space ContDiff

namespace PhyslibBridge

/-- Physlib's `Time × Space` as a continuous linear map onto our space-time `ℝ × ℝ × ℝ × ℝ`:
`(t, x) ↦ (t, x₀, x₁, x₂)`. -/
def ptCLM : Time × Space →L[ℝ] Spacetime :=
  (Time.toRealCLM.comp (ContinuousLinearMap.fst ℝ Time Space)).prod
    (((Space.coordCLM 0).comp (ContinuousLinearMap.snd ℝ Time Space)).prod
    (((Space.coordCLM 1).comp (ContinuousLinearMap.snd ℝ Time Space)).prod
    ((Space.coordCLM 2).comp (ContinuousLinearMap.snd ℝ Time Space))))

/-- The point of our space-time with Physlib time `t` and position `x`. -/
def pt (t : Time) (x : Space) : Spacetime := ptCLM (t, x)

lemma pt_eq (t : Time) (x : Space) : pt t x = (t.val, x 0, x 1, x 2) := by
  simp [pt, ptCLM, Space.coordCLM_apply, Space.coord_apply, Time.toRealCLM]

/-- Our space-time unit vector for Physlib's spatial direction `i`. -/
def eS : Fin 3 → Spacetime := ![eX, eY, eZ]

/-- Scalar fields: ours (on `ℝ⁴`) to Physlib's (`Time → Space → ℝ`). -/
def toP (f : ScalarField) : Time → Space → ℝ := fun t x => f (pt t x)

/-- Vector fields: ours (three component functions on `ℝ⁴`) to Physlib's
(`Time → Space → EuclideanSpace ℝ (Fin 3)`). -/
def toPV (A : VectorField) : Time → Space → EuclideanSpace ℝ (Fin 3) :=
  fun t x => WithLp.toLp 2 ![A.x (pt t x), A.y (pt t x), A.z (pt t x)]

/-- The `i`-th component of one of our vector fields. -/
def comp (A : VectorField) : Fin 3 → ScalarField := ![A.x, A.y, A.z]

@[simp] lemma toPV_apply (A : VectorField) (t : Time) (x : Space) (i : Fin 3) :
    toPV A t x i = comp A i (pt t x) := by
  fin_cases i <;> rfl

lemma hasFDerivAt_pt_space (t : Time) (x : Space) :
    HasFDerivAt (fun y : Space => pt t y)
      (ptCLM.comp (ContinuousLinearMap.inr ℝ Time Space)) x := by
  have h : HasFDerivAt (fun y : Space => ((t, y) : Time × Space))
      (ContinuousLinearMap.inr ℝ Time Space) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ptCLM.hasFDerivAt.comp x h

lemma hasFDerivAt_pt_time (t : Time) (x : Space) :
    HasFDerivAt (fun s : Time => pt s x)
      (ptCLM.comp (ContinuousLinearMap.inl ℝ Time Space)) t := by
  have h : HasFDerivAt (fun s : Time => ((s, x) : Time × Space))
      (ContinuousLinearMap.inl ℝ Time Space) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact ptCLM.hasFDerivAt.comp t h

lemma ptCLM_basis (i : Fin 3) : ptCLM (0, Space.basis i) = eS i := by
  fin_cases i <;>
    simp [ptCLM, eS, eX, eY, eZ, Space.coordCLM_apply, Space.coord_apply, Space.basis_apply,
      Time.toRealCLM]

lemma ptCLM_one : ptCLM ((1 : Time), (0 : Space)) = eT := by
  simp [ptCLM, eT, Space.coordCLM_apply, Space.coord_apply, Time.toRealCLM, Time.one_val]

/-- Physlib's spatial partial derivative `∂[i]` of a transported field is the transport of our
partial derivative along `eS i` (`∂[0] ↔ dx`, `∂[1] ↔ dy`, `∂[2] ↔ dz`). -/
lemma deriv_toP {f : ScalarField} (hf : Differentiable ℝ f) (i : Fin 3) (t : Time) (x : Space) :
    Space.deriv i (toP f t) x = toP (pd (eS i) f) t x := by
  have h := (hf (pt t x)).hasFDerivAt.comp x (hasFDerivAt_pt_space t x)
  rw [Space.deriv_eq, show toP f t = f ∘ fun y => pt t y from rfl, h.fderiv]
  simp [toP, pd, ← ptCLM_basis]

lemma deriv_toP' {f : ScalarField} (hf : Differentiable ℝ f) (t : Time) (x : Space) (i : Fin 3) :
    Space.deriv i (fun y => f (pt t y)) x = toP (pd (eS i) f) t x :=
  deriv_toP hf i t x

/-- Physlib's time derivative `∂ₜ` of a transported field is the transport of our `dt`. -/
lemma dt_toP {f : ScalarField} (hf : Differentiable ℝ f) (t : Time) (x : Space) :
    ∂ₜ (fun s => toP f s x) t = toP (dt f) t x := by
  have h := (hf (pt t x)).hasFDerivAt.comp t (hasFDerivAt_pt_time t x)
  rw [Time.deriv_eq, show (fun s => toP f s x) = f ∘ fun s => pt s x from rfl, h.fderiv]
  simp [toP, pd, ← ptCLM_one]
/-! ### Vector calculus operators agree -/

lemma comp_differentiable {A : VectorField} (hA : A.ContDiff 1) (i : Fin 3) :
    Differentiable ℝ (comp A i) := by
  obtain ⟨hx, hy, hz⟩ := hA
  fin_cases i
  · exact hx.differentiable one_ne_zero
  · exact hy.differentiable one_ne_zero
  · exact hz.differentiable one_ne_zero

lemma toPV_component (A : VectorField) (t : Time) (i : Fin 3) :
    (fun y => toPV A t y i) = toP (comp A i) t := by
  funext y; simp [toP]

lemma toPV_component_time (A : VectorField) (x : Space) (i : Fin 3) :
    (fun s => toPV A s x i) = fun s => toP (comp A i) s x := by
  funext s; simp [toP]

/-- Physlib's gradient `∇` agrees with ours. -/
theorem grad_toP {f : ScalarField} (hf : Differentiable ℝ f) (t : Time) (x : Space) :
    ∇ (toP f t) x = toPV (grad f) t x := by
  ext i
  simp only [Space.grad, toPV_apply]
  rw [deriv_toP hf]
  fin_cases i <;> rfl

/-- Physlib's divergence `∇ ⬝` agrees with ours. -/
theorem div_toPV {A : VectorField} (hA : A.ContDiff 1) (t : Time) (x : Space) :
    (∇ ⬝ toPV A t) x = toP (div A) t x := by
  simp only [Space.div, toPV_component, deriv_toP (comp_differentiable hA _),
    Fin.sum_univ_three]
  rfl

/-- Physlib's curl `∇ ⨯` agrees with ours. -/
theorem curl_toPV {A : VectorField} (hA : A.ContDiff 1) (t : Time) (x : Space) :
    (∇ ⨯ toPV A t) x = toPV (curl A) t x := by
  have d1 := deriv_toP' (comp_differentiable hA 0) t x
  have d2 := deriv_toP' (comp_differentiable hA 1) t x
  have d3 := deriv_toP' (comp_differentiable hA 2) t x
  simp only [comp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at d1 d2 d3
  ext i
  fin_cases i <;>
    simp [Space.curl, d1, d2, d3, curl, comp, eS, toP]

lemma differentiable_time {f : ScalarField} (hf : Differentiable ℝ f) (x : Space) :
    Differentiable ℝ (fun s => toP f s x) := fun t =>
  ((hf (pt t x)).hasFDerivAt.comp t (hasFDerivAt_pt_time t x)).differentiableAt

lemma toPV_differentiable_time {A : VectorField} (hA : A.ContDiff 1) (x : Space) :
    Differentiable ℝ (fun s => toPV A s x) :=
  Time.differentiable_euclid fun i => by
    rw [toPV_component_time]; exact differentiable_time (comp_differentiable hA i) x

/-- Physlib's time derivative `∂ₜ` of a vector field agrees with our `dtV`. -/
theorem dtV_toPV {A : VectorField} (hA : A.ContDiff 1) (t : Time) (x : Space) :
    ∂ₜ (fun s => toPV A s x) t = toPV (dtV A) t x := by
  ext i
  rw [← Time.deriv_euclid (toPV_differentiable_time hA x), toPV_component_time,
    dt_toP (comp_differentiable hA i), toPV_apply]
  fin_cases i <;> rfl

/-! ### The inverse coordinate map and transport back -/

/-- Our space-time point `(t, x, y, z)` as Physlib's `(Time, Space)`. -/
def spt (p : Spacetime) : Time × Space := (⟨p.1⟩, ⟨![p.2.1, p.2.2.1, p.2.2.2]⟩)

lemma pt_spt (p : Spacetime) : pt (spt p).1 (spt p).2 = p := by
  obtain ⟨a, b, c, d⟩ := p
  simp [pt_eq, spt]

lemma spt_pt (t : Time) (x : Space) : spt (pt t x) = (t, x) := by
  refine Prod.ext rfl (Space.eq_of_val ?_)
  funext i
  fin_cases i <;> simp [spt, pt_eq]

/-- `ptCLM` is a continuous linear equivalence. -/
def ptCLE : (Time × Space) ≃L[ℝ] Spacetime :=
  LinearEquiv.toContinuousLinearEquiv
    { ptCLM.toLinearMap with
      invFun := spt
      left_inv := fun q => spt_pt q.1 q.2
      right_inv := pt_spt }

/-- Physlib scalar fields back to ours. -/
def ofP (f : Time → Space → ℝ) : ScalarField := fun p => f (spt p).1 (spt p).2

/-- Physlib vector fields back to ours. -/
def ofPV (E : Time → Space → EuclideanSpace ℝ (Fin 3)) : VectorField :=
  ⟨fun p => E (spt p).1 (spt p).2 0, fun p => E (spt p).1 (spt p).2 1,
    fun p => E (spt p).1 (spt p).2 2⟩

@[simp] lemma toP_ofP (f : Time → Space → ℝ) : toP (ofP f) = f := by
  funext t x; simp [toP, ofP, spt_pt]

@[simp] lemma ofP_toP (f : ScalarField) : ofP (toP f) = f := by
  funext p; simp [toP, ofP, pt_spt]

@[simp] lemma toPV_ofPV (E : Time → Space → EuclideanSpace ℝ (Fin 3)) : toPV (ofPV E) = E := by
  funext t x; ext i; fin_cases i <;> simp [ofPV, comp, spt_pt]

@[simp] lemma ofPV_toPV (A : VectorField) : ofPV (toPV A) = A := by
  ext p <;> simp [ofPV, comp, pt_spt]

lemma toP_injective : Function.Injective toP := fun f g h => by
  rw [← ofP_toP f, h, ofP_toP]

lemma toPV_injective : Function.Injective toPV := fun A B h => by
  rw [← ofPV_toPV A, h, ofPV_toPV]

lemma toP_ext_iff {f g : ScalarField} : (∀ t x, toP f t x = toP g t x) ↔ f = g :=
  ⟨fun h => toP_injective (funext fun t => funext fun x => h t x), fun h _ _ => h ▸ rfl⟩

lemma toPV_ext_iff {A B : VectorField} : (∀ t x, toPV A t x = toPV B t x) ↔ A = B :=
  ⟨fun h => toPV_injective (funext fun t => funext fun x => h t x), fun h _ _ => h ▸ rfl⟩

@[simp] lemma toPV_add (A B : VectorField) (t : Time) (x : Space) :
    toPV (A + B) t x = toPV A t x + toPV B t x := by
  ext i; fin_cases i <;> rfl

@[simp] lemma toPV_neg (A : VectorField) (t : Time) (x : Space) :
    toPV (-A) t x = -toPV A t x := by
  ext i; fin_cases i <;> rfl

@[simp] lemma toPV_smul (c : ℝ) (A : VectorField) (t : Time) (x : Space) :
    toPV (c • A) t x = c • toPV A t x := by
  ext i; fin_cases i <;> rfl

@[simp] lemma toP_smul (c : ℝ) (f : ScalarField) (t : Time) (x : Space) :
    toP (c • f) t x = c * toP f t x := rfl

/-- Smoothness transfers from Physlib fields (`ContDiff` of the uncurried map) to ours. -/
lemma ofPV_contDiff {n : WithTop ℕ∞} {E : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (hE : ContDiff ℝ n ↿E) : (ofPV E).ContDiff n := by
  have h : ∀ i : Fin 3, ContDiff ℝ n (fun p : Spacetime => (↿E (ptCLE.symm p)) i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hE).comp ptCLE.symm.contDiff
  exact ⟨h 0, h 1, h 2⟩

lemma ofP_contDiff {n : WithTop ℕ∞} {f : Time → Space → ℝ} (hf : ContDiff ℝ n ↿f) :
    ContDiff ℝ n (ofP f) :=
  hf.comp ptCLE.symm.contDiff

/-- Smoothness transfers from our fields to Physlib's. -/
lemma toP_contDiff {n : WithTop ℕ∞} {f : ScalarField} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n ↿(toP f) :=
  hf.comp ptCLM.contDiff

lemma toPV_contDiff {n : WithTop ℕ∞} {A : VectorField} (hA : A.ContDiff n) :
    ContDiff ℝ n ↿(toPV A) := by
  rw [contDiff_piLp]
  intro i
  have : (fun q : Time × Space => ↿(toPV A) q i) = comp A i ∘ ptCLM := by
    funext q; exact toPV_apply A q.1 q.2 i
  rw [this]
  obtain ⟨hx, hy, hz⟩ := hA
  fin_cases i
  · exact hx.comp ptCLM.contDiff
  · exact hy.comp ptCLM.contDiff
  · exact hz.comp ptCLM.contDiff

/-! ### Physlib's Maxwell equations, SI form, and units -/

/-- **Physlib's Maxwell equations** in three dimensions: the conjunction of the conclusions of
`Electromagnetism.ThreeDimension.gaussLawElectric`, `gaussLawMagnetic`, `ampereLaw` and
`faradayLaw`, verbatim, for arbitrary fields `E B J` and charge density `ρ` on Physlib's
`Time → Space → …`, in SI form with the constants of `𝓕 : FreeSpace`. -/
def PhyslibMaxwell (𝓕 : FreeSpace) (E B : Time → Space → EuclideanSpace ℝ (Fin 3))
    (ρ : Time → Space → ℝ) (J : Time → Space → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t x, (∇ ⬝ E t) x = ρ t x / 𝓕.ε₀ ∧ (∇ ⬝ B t) x = 0 ∧
    (∇ ⨯ B t) x = 𝓕.μ₀ • J t x + 𝓕.μ₀ • 𝓕.ε₀ • ∂ₜ (fun t => E t x) t ∧
    (∇ ⨯ E t) x = -∂ₜ (fun t => B t x) t

/-- The same four SI equations stated with our operators on our types. -/
def SIEquations (ε₀ μ₀ : ℝ) (E B : VectorField) (ρ : ScalarField) (J : VectorField) : Prop :=
  div E = ε₀⁻¹ • ρ ∧ div B = 0 ∧ curl B = μ₀ • J + (μ₀ * ε₀) • dtV E ∧ curl E = -dtV B

/-- **Operator bridge for the full system.** For `C¹` fields, Physlib's Maxwell equations of the
transported fields are exactly the SI equations with our `div`, `curl`, `dtV`. -/
theorem physlibMaxwell_iff_SI (𝓕 : FreeSpace) {E B J : VectorField} {ρ : ScalarField}
    (hE : E.ContDiff 1) (hB : B.ContDiff 1) :
    PhyslibMaxwell 𝓕 (toPV E) (toPV B) (toP ρ) (toPV J) ↔
      SIEquations 𝓕.ε₀ 𝓕.μ₀ E B ρ J := by
  simp only [PhyslibMaxwell, SIEquations, div_toPV hE, div_toPV hB, curl_toPV hE,
    curl_toPV hB, dtV_toPV hE, dtV_toPV hB, smul_smul]
  rw [← toP_ext_iff, ← toP_ext_iff, ← toPV_ext_iff, ← toPV_ext_iff]
  simp only [toPV_add, toPV_smul, toPV_neg, toP, Pi.zero_apply, forall_and]
  simp only [div_eq_inv_mul]
  rfl

/-- Maxwell's constants as a Physlib `FreeSpace`: `ε₀ = 1/k`, `μ₀ = 4πμ`. -/
def freeSpace (μ k : ℝ) (hμ : 0 < μ) (hk : 0 < k) : FreeSpace :=
  ⟨k⁻¹, 4 * π * μ, inv_pos.2 hk, by positivity⟩

@[simp] lemma freeSpace_ε₀ (μ k : ℝ) (hμ : 0 < μ) (hk : 0 < k) :
    (freeSpace μ k hμ hk).ε₀ = k⁻¹ := rfl

@[simp] lemma freeSpace_μ₀ (μ k : ℝ) (hμ : 0 < μ) (hk : 0 < k) :
    (freeSpace μ k hμ hk).μ₀ = 4 * π * μ := rfl

/-- **Units lemma (Maxwell's electromagnetic units ↔ SI).** With the constitutive relation
`E = k D` (`k > 0`, `μ > 0`), Heaviside's equations in Maxwell's units
`div (μH) = 0, curl E = −∂(μH)/∂t, curl H = 4π (J + ∂D/∂t), div D = e`
are equivalent to the SI equations for `E`, `B = μH`, charge `e`, current `J`, with
`ε₀ = 1/k` and `μ₀ = 4πμ`. Equivalently `H_SI = H / 4π` and `D_SI = D`: the `4π` of
Maxwell's (unrationalised) units is absorbed into `μ₀`. -/
theorem heaviside_iff_SI (S : HeavisideFields) (hμ : S.μ ≠ 0) (hk : S.k ≠ 0)
    (hEk : S.E = S.k • S.D)
    (hH : S.Hv.ContDiff 1) (hE : S.E.ContDiff 1) :
    S.Equations ↔ SIEquations S.k⁻¹ (4 * π * S.μ) S.E (S.μ • S.Hv) S.e S.J := by
  have hD : S.D = S.k⁻¹ • S.E := by rw [hEk]; ext X <;> simp [hk]
  have hDc : S.D.ContDiff 1 := hD ▸ hE.smul _
  have hdivE : div S.E = S.k • div S.D := by rw [hEk, div_smul _ hDc]
  have hdtD : dtV S.D = S.k⁻¹ • dtV S.E := by rw [hD, dtV_smul _ hE]
  have hcurlB : curl (S.μ • S.Hv) = S.μ • curl S.Hv := curl_smul _ hH
  have e1 : (4 * π * S.μ) • S.J + (4 * π * S.μ * S.k⁻¹) • dtV S.E =
      S.μ • ((4 * π) • (S.J + S.k⁻¹ • dtV S.E)) := by
    ext X <;> simp <;> ring
  have cancelV : ∀ U V : VectorField, S.μ • U = S.μ • V ↔ U = V := by
    intro U V
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have hx := fun X => congrArg (fun W : VectorField => W.x X) h
    have hy := fun X => congrArg (fun W : VectorField => W.y X) h
    have hz := fun X => congrArg (fun W : VectorField => W.z X) h
    simp only [VectorField.smul_x, VectorField.smul_y, VectorField.smul_z, Pi.smul_apply,
      smul_eq_mul, mul_right_inj' hμ] at hx hy hz
    ext X
    exacts [hx X, hy X, hz X]
  have cancelS : S.k • div S.D = S.k • S.e ↔ div S.D = S.e := (smul_right_injective _ hk).eq_iff
  simp only [HeavisideFields.Equations, SIEquations, inv_inv, hdivE, hcurlB, hdtD, e1, cancelV,
    cancelS]
  tauto

/-- **Bridge (iff).** For fields with `E = k D`, `k, μ > 0`, `C¹` `H` and `E`: Heaviside's
equations in Maxwell's units hold iff Physlib's Maxwell equations hold for the transported
`E`, `B = μH`, `ρ = e`, `J` in the free space `ε₀ = 1/k`, `μ₀ = 4πμ`. -/
theorem heaviside_iff_physlibMaxwell (S : HeavisideFields) (hμ : 0 < S.μ) (hk : 0 < S.k)
    (hEk : S.E = S.k • S.D) (hH : S.Hv.ContDiff 1) (hE : S.E.ContDiff 1) :
    S.Equations ↔ PhyslibMaxwell (freeSpace S.μ S.k hμ hk) (toPV S.E) (toPV (S.μ • S.Hv))
      (toP S.e) (toPV S.J) := by
  rw [physlibMaxwell_iff_SI _ hE (hH.smul _), heaviside_iff_SI S hμ.ne' hk.ne' hEk hH hE]
  rfl

end PhyslibBridge

open PhyslibBridge

/-- **Main bridge theorem: Maxwell (1865, with the 1873 sign) ⟹ Physlib.** Every solution of
the corrected system at rest, with `μ, k > 0`, satisfies Physlib's four Maxwell equations
(`gaussLawElectric`, `gaussLawMagnetic`, `ampereLaw`, `faradayLaw` in the form of
`Electromagnetism.ThreeDimension`) for `E = (P,Q,R)`, `B = μ(α,β,γ)`, `ρ = e`, `J = (p,q,r)`,
in the free space `ε₀ = 1/k`, `μ₀ = 4πμ`. -/
theorem Maxwell1873.physlibMaxwell (M : Maxwell1873) (hrest : M.v = 0) (hμ : 0 < M.μ)
    (hk : 0 < M.k) :
    PhyslibMaxwell (freeSpace M.μ M.k hμ hk) (toPV M.E) (toPV M.B) (toP M.e) (toPV M.J) :=
  (heaviside_iff_physlibMaxwell M.toFields hμ hk M.eqE_vec (M.Hv_smooth hμ.ne')
    (M.E_smooth hrest)).1 (M.heaviside hrest).1

/-- Physlib fields back in Maxwell's units: `μ = μ₀/4π`, `k = 1/ε₀`, `H = B/μ`, `D = ε₀ E`,
`e = ρ`; the specific resistance `r` is not part of Physlib's free-space theory and is left as a
parameter. -/
def ofPhyslib (𝓕 : FreeSpace) (r : ℝ) (E B : Time → Space → EuclideanSpace ℝ (Fin 3))
    (ρ : Time → Space → ℝ) (J : Time → Space → EuclideanSpace ℝ (Fin 3)) : HeavisideFields :=
  ⟨𝓕.μ₀ / (4 * π), 𝓕.ε₀⁻¹, r, (4 * π / 𝓕.μ₀) • ofPV B, ofPV E, 𝓕.ε₀ • ofPV E, ofPV J, ofP ρ⟩

/-- **Converse bridge: Physlib ⟹ Heaviside in Maxwell's units.** Any `C¹` fields satisfying
Physlib's Maxwell equations give, transported back, a solution of Heaviside's four equations in
Maxwell's units with `E = k D`. -/
theorem heaviside_of_physlibMaxwell (𝓕 : FreeSpace) (r : ℝ)
    {E B J : Time → Space → EuclideanSpace ℝ (Fin 3)} {ρ : Time → Space → ℝ}
    (hE : ContDiff ℝ 1 ↿E) (hB : ContDiff ℝ 1 ↿B) (h : PhyslibMaxwell 𝓕 E B ρ J) :
    (ofPhyslib 𝓕 r E B ρ J).Equations ∧
      (ofPhyslib 𝓕 r E B ρ J).E = (ofPhyslib 𝓕 r E B ρ J).k • (ofPhyslib 𝓕 r E B ρ J).D := by
  set S := ofPhyslib 𝓕 r E B ρ J
  have hμ : 0 < S.μ := div_pos 𝓕.μ₀_pos (by positivity)
  have hk : 0 < S.k := inv_pos.2 𝓕.ε₀_pos
  have hEk : S.E = S.k • S.D := by
    ext X <;> simp [S, ofPhyslib, 𝓕.ε₀_ne_zero]
  have hBμ : S.μ • S.Hv = ofPV B := by
    have : 𝓕.μ₀ ≠ 0 := 𝓕.μ₀_ne_zero
    ext X <;> simp [S, ofPhyslib] <;> field_simp
  have h𝓕 : freeSpace S.μ S.k hμ hk = 𝓕 := by
    cases 𝓕; simp only [freeSpace, S, ofPhyslib, inv_inv]; congr 1; field_simp
  refine ⟨?_, hEk⟩
  have hHc : S.Hv.ContDiff 1 := (ofPV_contDiff hB).smul _
  rw [heaviside_iff_physlibMaxwell S hμ hk hEk hHc (ofPV_contDiff hE), hBμ, h𝓕]
  simpa [S, ofPhyslib] using h

/-! ### Physlib's covariant formulation: potentials, four-current, `IsExtrema` -/

namespace PhyslibBridge

/-- Our potentials `(Ψ; F, G, H)` as a Physlib electromagnetic four-potential
(scalar potential `φ = Ψ`, vector potential `A = (F, G, H)`). -/
def toEMPotential (c : SpeedOfLight) (Ψ : ScalarField) (A : VectorField) :
    ElectromagneticPotential 3 :=
  ElectromagneticPotential.ofPotentials c (toP Ψ) (toPV A)

/-- Our charge `e` and conduction current `J` as a Physlib four-current `(c e, J)`. -/
def toLorentzCurrent (c : SpeedOfLight) (e : ScalarField) (J : VectorField) :
    LorentzCurrentDensity 3 := fun x => ⟨fun μ =>
  match μ with
  | Sum.inl 0 => c * (SpaceTime.timeSlice c).symm (toP e) x
  | Sum.inr i => (SpaceTime.timeSlice c).symm (toPV J) x i⟩

@[simp] lemma toLorentzCurrent_chargeDensity (c : SpeedOfLight) (e : ScalarField)
    (J : VectorField) : (toLorentzCurrent c e J).chargeDensity c = toP e := by
  funext t x
  simp [LorentzCurrentDensity.chargeDensity, toLorentzCurrent, SpaceTime.timeSlice]

@[simp] lemma toLorentzCurrent_currentDensity (c : SpeedOfLight) (e : ScalarField)
    (J : VectorField) : (toLorentzCurrent c e J).currentDensity c = toPV J := by
  funext t x
  ext i
  simp [LorentzCurrentDensity.currentDensity, toLorentzCurrent, SpaceTime.timeSlice]

lemma toLorentzCurrent_contDiff {n : WithTop ℕ∞} (c : SpeedOfLight) {e : ScalarField}
    {J : VectorField} (he : ContDiff ℝ n e) (hJ : J.ContDiff n) :
    ContDiff ℝ n (toLorentzCurrent c e J) := by
  have he' := (toP_contDiff he).comp (SpaceTime.toTimeAndSpace c).contDiff
  have hJ' := (toPV_contDiff hJ).comp (SpaceTime.toTimeAndSpace c).contDiff
  rw [← SpaceTime.contDiff_vector]
  intro μ
  match μ with
  | Sum.inl 0 => exact contDiff_const.mul he'
  | Sum.inr i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hJ'

lemma toEMPotential_contDiff {n : WithTop ℕ∞} (c : SpeedOfLight) {Ψ : ScalarField}
    {A : VectorField} (hΨ : ContDiff ℝ n Ψ) (hA : A.ContDiff n) :
    ContDiff ℝ n (toEMPotential c Ψ A) :=
  ElectromagneticPotential.contDiff_ofPotentials c _ _ (toP_contDiff hΨ) (toPV_contDiff hA)

/-- Physlib's electric field of our potentials is our `−(∂A/∂t + ∇Ψ)`. -/
theorem toEMPotential_electricField (c : SpeedOfLight) {Ψ : ScalarField} {A : VectorField}
    (hΨ : Differentiable ℝ Ψ) (hA : A.ContDiff 1) :
    (toEMPotential c Ψ A).electricField c = toPV (-(dtV A + grad Ψ)) := by
  funext t x
  simp only [toEMPotential, ElectromagneticPotential.ofPotentials_electricField, grad_toP hΨ,
    dtV_toPV hA, toPV_neg, toPV_add]
  abel

/-- Physlib's magnetic field of our potentials is our `curl A`. -/
theorem toEMPotential_magneticField (c : SpeedOfLight) {Ψ : ScalarField} {A : VectorField}
    (hA : A.ContDiff 1) :
    (toEMPotential c Ψ A).magneticField c = toPV (curl A) := by
  funext t x
  simp only [toEMPotential, ElectromagneticPotential.ofPotentials_magneticField, curl_toPV hA]

end PhyslibBridge

/-- **Strong bridge: Maxwell ⟹ Physlib's variational Maxwell equations.** For a solution of the
corrected system at rest with smooth potentials, charge and current, Maxwell's potentials
`(Ψ; F, G, H)` and four-current `(c e; p, q, r)` are an extremum of Physlib's electromagnetic
Lagrangian (`Electromagnetism.ElectromagneticPotential.IsExtrema`) in the free space
`ε₀ = 1/k`, `μ₀ = 4πμ`, and Physlib's electric and magnetic fields of these potentials are
Maxwell's `E` and `B = μH`. -/
theorem Maxwell1873.isExtrema (M : Maxwell1873) (hrest : M.v = 0) (hμ : 0 < M.μ)
    (hk : 0 < M.k) (hA : M.A.ContDiff ∞) (hΨ : ContDiff ℝ ∞ M.Ψ) (he : ContDiff ℝ ∞ M.e)
    (hJ : M.J.ContDiff ∞) :
    ElectromagneticPotential.IsExtrema (freeSpace M.μ M.k hμ hk)
        (toEMPotential (freeSpace M.μ M.k hμ hk).c M.Ψ M.A)
        (toLorentzCurrent (freeSpace M.μ M.k hμ hk).c M.e M.J) ∧
      (toEMPotential (freeSpace M.μ M.k hμ hk).c M.Ψ M.A).electricField
        (freeSpace M.μ M.k hμ hk).c = toPV M.E ∧
      (toEMPotential (freeSpace M.μ M.k hμ hk).c M.Ψ M.A).magneticField
        (freeSpace M.μ M.k hμ hk).c = toPV M.B := by
  set 𝓕 := freeSpace M.μ M.k hμ hk
  set V := toEMPotential 𝓕.c M.Ψ M.A
  have hA1 : M.A.ContDiff 1 := hA.of_le (by simp)
  have hV : ContDiff ℝ ∞ V := toEMPotential_contDiff _ hΨ hA
  have hJ4 := toLorentzCurrent_contDiff 𝓕.c he hJ
  have hEV : V.electricField 𝓕.c = toPV M.E := by
    rw [toEMPotential_electricField _ (differentiable_of_contDiff2 M.Ψ_smooth) hA1,
      M.E_rest hrest]
  have hBV : V.magneticField 𝓕.c = toPV M.B := by
    rw [toEMPotential_magneticField _ hA1, Maxwell1865.B_eq_curl_A]
  refine ⟨?_, hEV, hBV⟩
  have P := M.physlibMaxwell hrest hμ hk
  rw [ElectromagneticPotential.isExtrema_iff_gauss_ampere_magneticFieldMatrix hV _ hJ4]
  intro t x
  obtain ⟨hG, -, hAm, -⟩ := P t x
  refine ⟨by rw [hEV, toLorentzCurrent_chargeDensity]; exact hG, fun i => ?_⟩
  rw [← ElectromagneticPotential.magneticField_curl_eq_magneticFieldMatrix V
    (hV.of_le (by simp)), hBV, hAm, hEV, toLorentzCurrent_currentDensity]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Cross-checks: our results re-derived from Physlib's theorems -/

/-- **Cross-check (div B = 0, Faraday) from Physlib.** For smooth potentials at rest, our
`div B = 0` and `curl E = −∂B/∂t` follow from Physlib's `gaussLawMagnetic` and `faradayLaw`
applied to the transported four-potential (independently of our own proofs
`Maxwell1865.div_magneticInduction`, `Maxwell1865.faraday`). -/
theorem Maxwell1865.divB_faraday_of_physlib (M : Maxwell1865) (hrest : M.v = 0)
    (𝓕 : FreeSpace) (hA : M.A.ContDiff ∞) (hΨ : ContDiff ℝ ∞ M.Ψ) :
    div M.B = 0 ∧ curl M.E = -dtV M.B := by
  set V := PhyslibBridge.toEMPotential 𝓕.c M.Ψ M.A
  have hA1 : M.A.ContDiff 1 := hA.of_le (by simp)
  have hV : ContDiff ℝ ∞ V := PhyslibBridge.toEMPotential_contDiff _ hΨ hA
  have hE : M.E = -(dtV M.A + grad M.Ψ) := by
    rw [M.E_eq, hrest]
    ext X <;> simp [cross] <;> ring
  have hEc : M.E.ContDiff 1 := by
    rw [hE]
    exact (VectorField.ContDiff.add ⟨contDiff_pd M.F_smooth _, contDiff_pd M.G_smooth _,
      contDiff_pd M.H_smooth _⟩ ⟨contDiff_pd M.Ψ_smooth _, contDiff_pd M.Ψ_smooth _,
      contDiff_pd M.Ψ_smooth _⟩).neg
  have hBc : M.B.ContDiff 1 := by rw [M.B_eq_curl_A]; exact
    ⟨(contDiff_pd M.H_smooth _).sub (contDiff_pd M.G_smooth _),
      (contDiff_pd M.F_smooth _).sub (contDiff_pd M.H_smooth _),
      (contDiff_pd M.G_smooth _).sub (contDiff_pd M.F_smooth _)⟩
  have hEV : V.electricField 𝓕.c = PhyslibBridge.toPV M.E := by
    rw [PhyslibBridge.toEMPotential_electricField _ (differentiable_of_contDiff2 M.Ψ_smooth) hA1,
      hE]
  have hBV : V.magneticField 𝓕.c = PhyslibBridge.toPV M.B := by
    rw [PhyslibBridge.toEMPotential_magneticField _ hA1, M.B_eq_curl_A]
  constructor
  · rw [← PhyslibBridge.toP_ext_iff]
    intro t x
    have h := ThreeDimension.gaussLawMagnetic (𝓕 := 𝓕) V t x hV
    rw [hBV, PhyslibBridge.div_toPV hBc] at h
    exact h
  · rw [← PhyslibBridge.toPV_ext_iff]
    intro t x
    have h := ThreeDimension.faradayLaw (𝓕 := 𝓕) V t x hV
    rw [hEV, hBV, PhyslibBridge.curl_toPV hEc, PhyslibBridge.dtV_toPV hBc] at h
    rw [PhyslibBridge.toPV_neg]
    exact h

namespace PhyslibBridge

/-- Our gauge function `χ` as a Physlib gauge function on `SpaceTime` (coordinates
`x⁰ = c t`), with the sign flipped: with Physlib's mostly-minus metric, `A^μ ↦ A^μ + ∂^μ χ'`
for `χ' = −χ` is our `A ↦ A + ∇χ`, `Ψ ↦ Ψ − ∂χ/∂t`. -/
def toGaugeFn (c : SpeedOfLight) (χ : ScalarField) : SpaceTime 3 → ℝ :=
  fun y => -χ (ptCLM (SpaceTime.toTimeAndSpace c y))

lemma timeSlice_symm_toP (c : SpeedOfLight) (f : ScalarField) (y : SpaceTime 3) :
    (SpaceTime.timeSlice c).symm (toP f) y = f (ptCLM (SpaceTime.toTimeAndSpace c y)) := rfl

lemma timeSlice_symm_toPV (c : SpeedOfLight) (A : VectorField) (y : SpaceTime 3) (i : Fin 3) :
    (SpaceTime.timeSlice c).symm (toPV A) y i =
      comp A i (ptCLM (SpaceTime.toTimeAndSpace c y)) :=
  toPV_apply A _ _ i

lemma hasFDerivAt_toGaugeFn (c : SpeedOfLight) {χ : ScalarField} (hχ : Differentiable ℝ χ)
    (y : SpaceTime 3) :
    HasFDerivAt (toGaugeFn c χ)
      (-((fderiv ℝ χ (ptCLM (SpaceTime.toTimeAndSpace c y))).comp
        (ptCLM.comp (SpaceTime.toTimeAndSpace c).toContinuousLinearMap))) y :=
  ((hχ _).hasFDerivAt.comp y
    (ptCLM.comp (SpaceTime.toTimeAndSpace c).toContinuousLinearMap).hasFDerivAt).neg

lemma deriv_toGaugeFn_inl (c : SpeedOfLight) {χ : ScalarField} (hχ : Differentiable ℝ χ)
    (y : SpaceTime 3) :
    SpaceTime.deriv (Sum.inl 0) (toGaugeFn c χ) y =
      -((1 / (c : ℝ)) * dt χ (ptCLM (SpaceTime.toTimeAndSpace c y))) := by
  rw [SpaceTime.deriv_eq, (hasFDerivAt_toGaugeFn c hχ y).fderiv]
  simp only [neg_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, SpaceTime.toTimeAndSpace_basis_inl',
    map_smul, smul_eq_mul, ptCLM_one]
  rfl

lemma deriv_toGaugeFn_inr (c : SpeedOfLight) {χ : ScalarField} (hχ : Differentiable ℝ χ)
    (y : SpaceTime 3) (i : Fin 3) :
    SpaceTime.deriv (Sum.inr i) (toGaugeFn c χ) y =
      -pd (eS i) χ (ptCLM (SpaceTime.toTimeAndSpace c y)) := by
  rw [SpaceTime.deriv_eq, (hasFDerivAt_toGaugeFn c hχ y).fderiv]
  simp only [neg_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, SpaceTime.toTimeAndSpace_basis_inr,
    ptCLM_basis]
  rfl

/-- **Gauge dictionary.** Physlib's gauge transformation of our four-potential by `toGaugeFn χ`
is the four-potential of our gauge-transformed potentials `(Ψ − ∂χ/∂t; A + ∇χ)`. -/
theorem gaugeTransform_toEMPotential (c : SpeedOfLight) {χ : ScalarField}
    (hχ : Differentiable ℝ χ) (Ψ : ScalarField) (A : VectorField) :
    ElectromagneticPotential.gaugeTransform (toGaugeFn c χ) (toEMPotential c Ψ A) =
      toEMPotential c (Ψ - dt χ) (A + grad χ) := by
  ext y μ
  rw [ElectromagneticPotential.gaugeTransform_apply]
  match μ with
  | Sum.inl 0 =>
    simp only [toEMPotential, ElectromagneticPotential.ofPotentials, Lorentz.Vector.apply_add,
      ElectromagneticPotential.ofGradient_apply, minkowskiMatrix.inl_0_inl_0,
      deriv_toGaugeFn_inl c hχ, timeSlice_symm_toP, Pi.sub_apply]
    ring
  | Sum.inr i =>
    simp only [toEMPotential, ElectromagneticPotential.ofPotentials, Lorentz.Vector.apply_add,
      ElectromagneticPotential.ofGradient_apply, minkowskiMatrix.inr_i_inr_i,
      deriv_toGaugeFn_inr c hχ, timeSlice_symm_toPV]
    fin_cases i <;> simp [comp, grad, eS]

/-- **Cross-check (gauge invariance) from Physlib.** Our gauge invariance of the fields,
`E = −(∂A/∂t + ∇Ψ)` and `B = curl A` unchanged under `A ↦ A + ∇χ`, `Ψ ↦ Ψ − ∂χ/∂t`, re-derived
from Physlib's `toFieldStrength_gaugeTransform` (gauge invariance of `F^μν`) through the gauge
dictionary `gaugeTransform_toEMPotential`, independently of our `Gauge.lean`. -/
theorem gauge_invariance_of_physlib (c : SpeedOfLight) {Ψ χ : ScalarField} {A : VectorField}
    (hΨ : ContDiff ℝ ∞ Ψ) (hA : A.ContDiff ∞) (hχ : ContDiff ℝ ∞ χ) :
    -(dtV (A + grad χ) + grad (Ψ - dt χ)) = -(dtV A + grad Ψ) ∧
      curl (A + grad χ) = curl A := by
  set V := toEMPotential c Ψ A
  set V' := toEMPotential c (Ψ - dt χ) (A + grad χ)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hgχ : (grad χ).ContDiff ∞ :=
    ⟨contDiff_pd_infty hχ _, contDiff_pd_infty hχ _, contDiff_pd_infty hχ _⟩
  have hΨ' : ContDiff ℝ ∞ (Ψ - dt χ) := hΨ.sub (contDiff_pd_infty hχ _)
  have hA' : (A + grad χ).ContDiff ∞ := hA.add hgχ
  have hVd : Differentiable ℝ V := (toEMPotential_contDiff c hΨ hA).differentiable (by simp)
  have hV'd : Differentiable ℝ V' := (toEMPotential_contDiff c hΨ' hA').differentiable (by simp)
  have hχ' : ContDiff ℝ 2 (toGaugeFn c χ) :=
    (hχ2.comp (ptCLM.comp (SpaceTime.toTimeAndSpace c).toContinuousLinearMap).contDiff).neg
  have hF : ∀ y, V'.toFieldStrength y = V.toFieldStrength y := by
    intro y
    simp only [V', ← gaugeTransform_toEMPotential c (differentiable_of_contDiff2 hχ2)]
    exact ElectromagneticPotential.toFieldStrength_gaugeTransform V _ hVd hχ' y
  have hE : V'.electricField c = V.electricField c := by
    funext t x
    ext i
    rw [ElectromagneticPotential.electricField_eq_toFieldStrength_eval _ t x i hV'd,
      ElectromagneticPotential.electricField_eq_toFieldStrength_eval _ t x i hVd, hF]
  have hB : V'.magneticField c = V.magneticField c := by
    rw [ElectromagneticPotential.magneticField_eq_magneticFieldMatrix _ hV'd,
      ElectromagneticPotential.magneticField_eq_magneticFieldMatrix _ hVd]
    simp only [ElectromagneticPotential.magneticFieldMatrix_eq, hF]
  have h1 : ∀ {B : VectorField}, B.ContDiff ∞ → B.ContDiff 1 :=
    fun h => h.of_le (by simp)
  rw [toEMPotential_electricField c (hΨ'.differentiable (by simp)) (h1 hA'),
    toEMPotential_electricField c (hΨ.differentiable (by simp)) (h1 hA)] at hE
  rw [toEMPotential_magneticField c (h1 hA'), toEMPotential_magneticField (Ψ := Ψ) c (h1 hA)]
    at hB
  exact ⟨toPV_injective hE, toPV_injective hB⟩

end PhyslibBridge

end Maxwell

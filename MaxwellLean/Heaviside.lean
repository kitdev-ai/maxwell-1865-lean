import MaxwellLean.Gauge

/-!
# The corrected system and Heaviside's four equations

For a medium at rest, the corrected (1873-sign) system `Maxwell1873` is equivalent, modulo
gauge, to Heaviside's four field equations (in Maxwell's units)

* `div (μH) = 0`,  `curl E = −∂(μH)/∂t`,  `curl H = 4π (J + ∂D/∂t)`,  `div D = e`,

together with the constitutive relations (E) `E = k D` and (F) `E = −ρ J`.

* `Maxwell1873.heaviside`: every solution of the corrected system satisfies Heaviside's
  equations; the physical fields are unchanged by gauge transformations
  (`Maxwell1873.toFields_gauge`).
* `Maxwell1873.exists_of_heaviside`: conversely, smooth fields satisfying Heaviside's equations
  come from a solution of the corrected system, **assuming the Poincaré lemma** on space-time
  (`PoincareDiv`, `PoincareCurl`: divergence-free smooth fields are curls, curl-free smooth
  fields are gradients). These are true on `ℝ × ℝ³` (homotopy formula with time as a smooth
  parameter) but not available in Mathlib, so they appear as explicit hypotheses.
* `Maxwell1873.potentials_unique_mod_gauge`: two solutions at rest with the same `B` and `E`
  have potentials differing by a gauge transformation, up to a function of `t` alone in `Ψ`.
-/

noncomputable section

namespace Maxwell

open Real
open scoped ContDiff

/-- The physical fields of Heaviside's formulation, with Maxwell's constants. -/
structure HeavisideFields where
  /-- Magnetic permeability `μ`. -/
  μ : ℝ
  /-- Electric elasticity `k`. -/
  k : ℝ
  /-- Specific resistance `ρ`. -/
  ρ : ℝ
  /-- Magnetic force `H`. -/
  Hv : VectorField
  /-- Electromotive force `E`. -/
  E : VectorField
  /-- Electric displacement `D`. -/
  D : VectorField
  /-- Conduction current `J`. -/
  J : VectorField
  /-- Free electricity (charge density) `e`. -/
  e : ScalarField

namespace HeavisideFields

variable (S : HeavisideFields)

/-- Heaviside's four equations. -/
def Equations : Prop :=
  div (S.μ • S.Hv) = 0 ∧ curl S.E = -dtV (S.μ • S.Hv) ∧
    curl S.Hv = (4 * π) • (S.J + dtV S.D) ∧ div S.D = S.e

/-- The constitutive relations (E) and (F). -/
def Constitutive : Prop := S.E = S.k • S.D ∧ S.E = (-S.ρ) • S.J

end HeavisideFields

/-- Poincaré lemma for divergence-free fields (assumed): every smooth divergence-free field on
space-time is the curl of a smooth field. -/
def PoincareDiv : Prop :=
  ∀ B : VectorField, B.ContDiff ∞ → div B = 0 → ∃ A : VectorField, A.ContDiff ∞ ∧ curl A = B

/-- Poincaré lemma for curl-free fields (assumed): every smooth curl-free field on space-time
is the gradient of a smooth function. -/
def PoincareCurl : Prop :=
  ∀ V : VectorField, V.ContDiff ∞ → curl V = 0 → ∃ φ : ScalarField, ContDiff ℝ ∞ φ ∧ V = grad φ

lemma contDiff_pd_infty {f : ScalarField} (hf : ContDiff ℝ ∞ f) (v : Spacetime) :
    ContDiff ℝ ∞ (pd v f) :=
  contDiff_infty.2 fun n => contDiff_pd (n := n) (hf.of_le (by exact_mod_cast le_top)) v

lemma dtV_contDiff_infty {A : VectorField} (hA : A.ContDiff ∞) : (dtV A).ContDiff ∞ :=
  ⟨contDiff_pd_infty hA.1 _, contDiff_pd_infty hA.2.1 _, contDiff_pd_infty hA.2.2 _⟩

lemma VectorField.ContDiff.two_of_infty {A : VectorField} (hA : A.ContDiff ∞) : A.ContDiff 2 :=
  hA.of_le (by simp)

namespace Maxwell1873

variable (M : Maxwell1873)

/-- The physical fields of a solution of the corrected system. -/
def toFields : HeavisideFields := ⟨M.μ, M.k, M.ρ, M.Hv, M.E, M.D, M.J, M.e⟩

/-- **Corrected system ⟹ Heaviside.** For a medium at rest, every solution of (A)–(F) with
the 1873 sign in (G) satisfies Heaviside's four equations and the constitutive relations. -/
theorem heaviside (hrest : M.v = 0) : M.toFields.Equations ∧ M.toFields.Constitutive :=
  ⟨⟨M.div_magneticInduction, M.faraday hrest, M.ampere_maxwell, M.eqG'_vec.symm⟩,
    M.eqE_vec, M.eqF_vec⟩

/-- The physical fields are gauge invariant, so `heaviside` descends to gauge classes. -/
theorem toFields_gauge (χ : ScalarField) (hχ : ContDiff ℝ 3 χ) :
    (M.gauge χ hχ).toFields = M.toFields := rfl

set_option linter.unusedSimpArgs false in
/-- **Heaviside ⟹ corrected system**, given the Poincaré lemma. Smooth fields `H`, `E`
satisfying Heaviside's equations and the constitutive relations are the fields of a solution
of the corrected system at rest: potentials `A`, `Ψ` with (B) and (D) exist. -/
theorem exists_of_heaviside (hPd : PoincareDiv) (hPc : PoincareCurl) (S : HeavisideFields)
    (hS : S.Equations) (hc : S.Constitutive) (hH : S.Hv.ContDiff ∞) (hE : S.E.ContDiff ∞) :
    ∃ M : Maxwell1873, M.v = 0 ∧ M.toFields = S := by
  obtain ⟨hdivB, hfar, hamp, hgauss⟩ := hS
  obtain ⟨hEk, hEρ⟩ := hc
  obtain ⟨A, hAsm, hcurlA⟩ := hPd _ (hH.smul _) hdivB
  have hA2 := hAsm.two_of_infty
  have hVsm : (S.E + dtV A).ContDiff ∞ := hE.add (dtV_contDiff_infty hAsm)
  have hcurlV : curl (S.E + dtV A) = 0 := by
    rw [curl_add (hE.of_le (by simp))
      ((dtV_contDiff_infty hAsm).of_le (by simp)), curl_dtV hA2, hcurlA, hfar]
    ext1 <;> simp
  obtain ⟨φ, hφsm, hV⟩ := hPc _ hVsm hcurlV
  have hφ2 : ContDiff ℝ 2 φ := hφsm.of_le (by simp)
  -- component facts
  have cA := fun (X : Spacetime) => And.intro (congrArg (fun W => W.x X) hcurlA)
    (And.intro (congrArg (fun W => W.y X) hcurlA) (congrArg (fun W => W.z X) hcurlA))
  have cV := fun (X : Spacetime) => And.intro (congrArg (fun W => W.x X) hV)
    (And.intro (congrArg (fun W => W.y X) hV) (congrArg (fun W => W.z X) hV))
  have cH := fun (X : Spacetime) => And.intro (congrArg (fun W => W.x X) hamp)
    (And.intro (congrArg (fun W => W.y X) hamp) (congrArg (fun W => W.z X) hamp))
  have cEk := fun (X : Spacetime) => And.intro (congrArg (fun W => W.x X) hEk)
    (And.intro (congrArg (fun W => W.y X) hEk) (congrArg (fun W => W.z X) hEk))
  have cEρ := fun (X : Spacetime) => And.intro (congrArg (fun W => W.x X) hEρ)
    (And.intro (congrArg (fun W => W.y X) hEρ) (congrArg (fun W => W.z X) hEρ))
  simp only [curl, grad, dtV, VectorField.smul_x, VectorField.smul_y, VectorField.smul_z,
    VectorField.add_x, VectorField.add_y, VectorField.add_z, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul] at cA cV cH cEk cEρ
  refine ⟨{
    μ := S.μ, F := A.x, G := A.y, H := A.z, α := S.Hv.x, β := S.Hv.y, γ := S.Hv.z,
    P := S.E.x, Q := S.E.y, R := S.E.z, Ψ := -φ, vx := 0, vy := 0, vz := 0,
    F_smooth := hA2.1, G_smooth := hA2.2.1, H_smooth := hA2.2.2, Ψ_smooth := hφ2.neg,
    eqB_α := fun X => (cA X).1.symm, eqB_β := fun X => (cA X).2.1.symm,
    eqB_γ := fun X => (cA X).2.2.symm,
    eqD_P := fun X => by
      have := (cV X).1
      simp only [dx, dy, dz, dt] at this ⊢ -- unfold abbreviations
      simp only [pd_neg, Pi.neg_apply, Pi.zero_apply]; linarith
    eqD_Q := fun X => by
      have := (cV X).2.1
      simp only [dx, dy, dz, dt] at this ⊢ -- unfold abbreviations
      simp only [pd_neg, Pi.neg_apply, Pi.zero_apply]; linarith
    eqD_R := fun X => by
      have := (cV X).2.2
      simp only [dx, dy, dz, dt] at this ⊢ -- unfold abbreviations
      simp only [pd_neg, Pi.neg_apply, Pi.zero_apply]; linarith
    k := S.k, ρ := S.ρ, p := S.J.x, q := S.J.y, r := S.J.z,
    p' := S.J.x + dt S.D.x, q' := S.J.y + dt S.D.y, r' := S.J.z + dt S.D.z,
    f := S.D.x, g := S.D.y, h := S.D.z, e := S.e,
    eqA_p := fun X => rfl, eqA_q := fun X => rfl, eqA_r := fun X => rfl,
    eqC_p := fun X => by rw [(cH X).1]; rfl
    eqC_q := fun X => by rw [(cH X).2.1]; rfl
    eqC_r := fun X => by rw [(cH X).2.2]; rfl
    eqE_P := fun X => (cEk X).1, eqE_Q := fun X => (cEk X).2.1, eqE_R := fun X => (cEk X).2.2,
    eqF_P := fun X => by rw [(cEρ X).1]; ring
    eqF_Q := fun X => by rw [(cEρ X).2.1]; ring
    eqF_R := fun X => by rw [(cEρ X).2.2]; ring
    eqG' := fun X => by rw [← hgauss]; rfl }, rfl, ?_⟩
  cases S
  rfl

/-- **Uniqueness modulo gauge.** Two solutions of the corrected system at rest, with smooth
potentials and the same magnetic induction `B` and electromotive force `E`, have potentials
related by a gauge transformation: `A' = A + ∇χ`, and `Ψ' − (Ψ − ∂χ/∂t)` has zero gradient
(it depends on `t` only). Assumes the curl-free Poincaré lemma. -/
theorem potentials_unique_mod_gauge (hPc : PoincareCurl) (M M' : Maxwell1873)
    (hrest : M.v = 0) (hrest' : M'.v = 0) (hA : M.A.ContDiff ∞) (hA' : M'.A.ContDiff ∞)
    (hB : M'.B = M.B) (hE : M'.E = M.E) :
    ∃ χ : ScalarField, ContDiff ℝ ∞ χ ∧ M'.A = M.A + grad χ ∧
      grad (M'.Ψ - (M.Ψ - dt χ)) = 0 := by
  have h1 : (M'.A - M.A).ContDiff 1 := (hA'.sub hA).of_le (by simp)
  have hcurl : curl (M'.A - M.A) = 0 := by
    rw [curl_sub (hA'.of_le (by simp)) (hA.of_le (by simp)),
      ← Maxwell1865.B_eq_curl_A, ← Maxwell1865.B_eq_curl_A, hB]
    ext1 <;> simp
  obtain ⟨χ, hχ, hχA⟩ := hPc _ (hA'.sub hA) hcurl
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hAeq : M'.A = M.A + grad χ := by
    rw [← hχA]; ext1 <;> simp
  refine ⟨χ, hχ, hAeq, ?_⟩
  have hE' := M'.E_rest hrest'
  rw [hE, M.E_rest hrest, hAeq, dtV_add (hA.of_le (by simp))
    (grad_contDiff hχ2), dtV_grad hχ2] at hE'
  have hΨ := differentiable_of_contDiff2 M.Ψ_smooth
  have hΨ' := differentiable_of_contDiff2 M'.Ψ_smooth
  have hdχ := differentiable_pd hχ2 eT
  rw [grad_sub hΨ' (hΨ.sub hdχ), grad_sub hΨ hdχ]
  ext X
  · have := congrArg (fun W => W.x X) hE'
    simp only [VectorField.neg_x, VectorField.add_x, Pi.neg_apply, Pi.add_apply] at this
    simp only [VectorField.sub_x, Pi.sub_apply, VectorField.zero_x, Pi.zero_apply]
    linarith
  · have := congrArg (fun W => W.y X) hE'
    simp only [VectorField.neg_y, VectorField.add_y, Pi.neg_apply, Pi.add_apply] at this
    simp only [VectorField.sub_y, Pi.sub_apply, VectorField.zero_y, Pi.zero_apply]
    linarith
  · have := congrArg (fun W => W.z X) hE'
    simp only [VectorField.neg_z, VectorField.add_z, Pi.neg_apply, Pi.add_apply] at this
    simp only [VectorField.sub_z, Pi.sub_apply, VectorField.zero_z, Pi.zero_apply]
    linarith

end Maxwell1873

end Maxwell

import MaxwellLean.Maxwell1865Full

/-!
# Gauge transformations of Maxwell's potentials

Maxwell (1865, (B) and (D)) works with the electromagnetic momentum `A = (F, G, H)` and the
electric potential `Ψ`. The transformation `A ↦ A + ∇χ`, `Ψ ↦ Ψ − ∂χ/∂t` leaves the magnetic
induction (B) and the electromotive force (D) unchanged, for any velocity field of the
conductor; Maxwell's own Treatise (Art. 616) transformation `A ↦ A + ∇χ` with `Ψ` fixed does
not (it shifts the electromotive force by `−∇(∂χ/∂t)`).

We lift the transformation to the structures `Maxwell1865`, `MaxwellAF`, `Maxwell1865Full` and
`Maxwell1873`: every solution of the equations gauge-transforms to a solution with the same
physical fields.
-/

noncomputable section

namespace Maxwell

/-- Gauge covariance of (B): `curl (A + ∇χ) = curl A`. -/
theorem curl_gauge {A : VectorField} {χ : ScalarField} (hA : A.ContDiff 1)
    (hχ : _root_.ContDiff ℝ 2 χ) : curl (A + grad χ) = curl A := by
  rw [curl_add hA (grad_contDiff hχ), curl_grad hχ]
  ext1 <;> simp

/-- The Art. 616 transformation `A ↦ A + ∇χ` with `Ψ` left alone changes the electromotive
force (D) by `−∇(∂χ/∂t)`. -/
theorem emf_gauge_vector_only {A v : VectorField} {Ψ χ : ScalarField} (hA : A.ContDiff 1)
    (hχ : _root_.ContDiff ℝ 2 χ) :
    cross v (curl (A + grad χ)) - dtV (A + grad χ) - grad Ψ
      = (cross v (curl A) - dtV A - grad Ψ) - grad (dt χ) := by
  rw [curl_gauge hA hχ, dtV_add hA (grad_contDiff hχ), dtV_grad hχ]
  ext1 <;> simp <;> abel

/-- The full gauge transformation `A ↦ A + ∇χ`, `Ψ ↦ Ψ − ∂χ/∂t` leaves (D) invariant, for any
velocity field `v` of the conductor. -/
theorem emf_gauge_invariant {A v : VectorField} {Ψ χ : ScalarField} (hA : A.ContDiff 1)
    (hΨ : Differentiable ℝ Ψ) (hχ : _root_.ContDiff ℝ 2 χ) :
    cross v (curl (A + grad χ)) - dtV (A + grad χ) - grad (Ψ - dt χ)
      = cross v (curl A) - dtV A - grad Ψ := by
  rw [curl_gauge hA hχ, dtV_add hA (grad_contDiff hχ), dtV_grad hχ,
    grad_sub hΨ (differentiable_pd hχ eT)]
  ext1 <;> simp <;> abel

namespace Maxwell1865

variable (M : Maxwell1865) (χ : ScalarField) (hχ : _root_.ContDiff ℝ 3 χ)

private lemma c2 : _root_.ContDiff ℝ 2 χ → ∀ e, Differentiable ℝ (pd e χ) :=
  fun h e => differentiable_pd h e

set_option linter.unusedSimpArgs false in
/-- Gauge transform of a solution of (B), (D): `A ↦ A + ∇χ`, `Ψ ↦ Ψ − ∂χ/∂t`, all field
strengths (`α, β, γ`, `P, Q, R`) and the velocity unchanged. Needs `χ ∈ C³` so that the new
potentials are again `C²`. -/
def gauge : Maxwell1865 :=
  have h2 : _root_.ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  { M with
    F := M.F + dx χ
    G := M.G + dy χ
    H := M.H + dz χ
    Ψ := M.Ψ - dt χ
    F_smooth := M.F_smooth.add (contDiff_pd (n := 2) hχ _)
    G_smooth := M.G_smooth.add (contDiff_pd (n := 2) hχ _)
    H_smooth := M.H_smooth.add (contDiff_pd (n := 2) hχ _)
    Ψ_smooth := M.Ψ_smooth.sub (contDiff_pd (n := 2) hχ _)
    eqB_α := fun X => by
      rw [M.eqB_α X]
      simp only [dx, dy, dz, dt]
      rw [pd_add_apply (differentiable_of_contDiff2 M.H_smooth) (c2 χ h2 _),
        pd_add_apply (differentiable_of_contDiff2 M.G_smooth) (c2 χ h2 _), pd_comm h2 eY eZ]
      ring
    eqB_β := fun X => by
      rw [M.eqB_β X]
      simp only [dx, dy, dz, dt]
      rw [pd_add_apply (differentiable_of_contDiff2 M.F_smooth) (c2 χ h2 _),
        pd_add_apply (differentiable_of_contDiff2 M.H_smooth) (c2 χ h2 _), pd_comm h2 eZ eX]
      ring
    eqB_γ := fun X => by
      rw [M.eqB_γ X]
      simp only [dx, dy, dz, dt]
      rw [pd_add_apply (differentiable_of_contDiff2 M.G_smooth) (c2 χ h2 _),
        pd_add_apply (differentiable_of_contDiff2 M.F_smooth) (c2 χ h2 _), pd_comm h2 eX eY]
      ring
    eqD_P := fun X => by
      rw [M.eqD_P X]
      simp only [dx, dy, dz, dt]
      rw [pd_add_apply (differentiable_of_contDiff2 M.F_smooth) (c2 χ h2 _),
        pd_sub (differentiable_of_contDiff2 M.Ψ_smooth) (c2 χ h2 _), pd_comm h2 eT eX]
      simp only [Pi.sub_apply]
      ring
    eqD_Q := fun X => by
      rw [M.eqD_Q X]
      simp only [dx, dy, dz, dt]
      rw [pd_add_apply (differentiable_of_contDiff2 M.G_smooth) (c2 χ h2 _),
        pd_sub (differentiable_of_contDiff2 M.Ψ_smooth) (c2 χ h2 _), pd_comm h2 eT eY]
      simp only [Pi.sub_apply]
      ring
    eqD_R := fun X => by
      rw [M.eqD_R X]
      simp only [dx, dy, dz, dt]
      rw [pd_add_apply (differentiable_of_contDiff2 M.H_smooth) (c2 χ h2 _),
        pd_sub (differentiable_of_contDiff2 M.Ψ_smooth) (c2 χ h2 _), pd_comm h2 eT eZ]
      simp only [Pi.sub_apply]
      ring }

@[simp] lemma gauge_A : (M.gauge χ hχ).A = M.A + grad χ := rfl
@[simp] lemma gauge_Ψ : (M.gauge χ hχ).Ψ = M.Ψ - dt χ := rfl
@[simp] lemma gauge_B : (M.gauge χ hχ).B = M.B := rfl
@[simp] lemma gauge_E : (M.gauge χ hχ).E = M.E := rfl
@[simp] lemma gauge_v : (M.gauge χ hχ).v = M.v := rfl

end Maxwell1865

/-- Gauge transform of a solution of (A)–(F); only the potentials change. -/
def MaxwellAF.gauge (M : MaxwellAF) (χ : ScalarField) (hχ : _root_.ContDiff ℝ 3 χ) :
    MaxwellAF :=
  { M with toMaxwell1865 := M.toMaxwell1865.gauge χ hχ }

/-- Gauge transform of a solution of all twenty 1865 equations. -/
def Maxwell1865Full.gauge (M : Maxwell1865Full) (χ : ScalarField)
    (hχ : _root_.ContDiff ℝ 3 χ) : Maxwell1865Full :=
  { M with toMaxwellAF := M.toMaxwellAF.gauge χ hχ }

/-- Gauge transform of a solution of the corrected (1873-sign) system. -/
def Maxwell1873.gauge (M : Maxwell1873) (χ : ScalarField) (hχ : _root_.ContDiff ℝ 3 χ) :
    Maxwell1873 :=
  { M with toMaxwellAF := M.toMaxwellAF.gauge χ hχ }

/-- Gauge transformations leave every physical field of the corrected system unchanged. -/
theorem Maxwell1873.gauge_fields (M : Maxwell1873) (χ : ScalarField)
    (hχ : _root_.ContDiff ℝ 3 χ) :
    (M.gauge χ hχ).Hv = M.Hv ∧ (M.gauge χ hχ).B = M.B ∧ (M.gauge χ hχ).E = M.E ∧
      (M.gauge χ hχ).D = M.D ∧ (M.gauge χ hχ).J = M.J ∧ (M.gauge χ hχ).e = M.e ∧
      (M.gauge χ hχ).A = M.A + grad χ ∧ (M.gauge χ hχ).Ψ = M.Ψ - dt χ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Maxwell

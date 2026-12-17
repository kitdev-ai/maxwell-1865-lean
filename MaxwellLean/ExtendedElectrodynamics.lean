import MaxwellLean.VectorIdentities

/-!
# Extended electrodynamics: the scalar field `C = div A + (1/c²) ∂φ/∂t`

If the potentials are made to obey the inhomogeneous wave equations `□φ = ρ/ε₀`, `□A = μ₀ J`
*without* imposing a gauge condition, the Lorenz scalar `C` obeys `□C = μ₀ (∂ρ/∂t + div J)`:
it is sourced only by a failure of charge continuity. (Modern SI notation; this is a side
result, not one of Maxwell's 1865 equations.)
-/

noncomputable section

namespace Maxwell


/-- d'Alembertian `k ∂²/∂t² − ∇²` with `k = 1/c²`. -/
def box (k : ℝ) (f : ScalarField) : ScalarField :=
  k • dt (dt f) - (dx (dx f) + dy (dy f) + dz (dz f))

lemma cd2_of_cd3 {f : ScalarField} (hf : _root_.ContDiff ℝ 3 f) : _root_.ContDiff ℝ 2 f :=
  hf.of_le (by norm_num)

lemma pd2_comm {f : ScalarField} (hf : _root_.ContDiff ℝ 3 f) (u w : Spacetime) :
    pd u (pd u (pd w f)) = pd w (pd u (pd u f)) := by
  rw [pd_comm (cd2_of_cd3 hf) u w, pd_comm (contDiff_pd (n := 2) hf u) u w]

lemma diff_pd2 {f : ScalarField} (hf : _root_.ContDiff ℝ 3 f) (u : Spacetime) :
    Differentiable ℝ (pd u (pd u f)) :=
  diff1 (contDiff_pd (n := 1) (contDiff_pd (n := 2) hf u) u)

/-- `□` commutes with any first partial derivative on `C³` fields. -/
lemma box_pd (k : ℝ) {f : ScalarField} (hf : _root_.ContDiff ℝ 3 f) (w : Spacetime) :
    box k (pd w f) = pd w (box k f) := by
  have hsm : Differentiable ℝ (k • pd eT (pd eT f)) := (diff_pd2 hf eT).const_smul k
  have h12 : Differentiable ℝ (pd eX (pd eX f) + pd eY (pd eY f)) :=
    (diff_pd2 hf eX).add (diff_pd2 hf eY)
  have h123 : Differentiable ℝ (pd eX (pd eX f) + pd eY (pd eY f) + pd eZ (pd eZ f)) :=
    h12.add (diff_pd2 hf eZ)
  simp only [box, dt, dx, dy, dz]
  rw [pd_sub hsm h123, pd_const_smul k (diff_pd2 hf eT), pd_add h12 (diff_pd2 hf eZ),
    pd_add (diff_pd2 hf eX) (diff_pd2 hf eY),
    pd2_comm hf eT w, pd2_comm hf eX w, pd2_comm hf eY w, pd2_comm hf eZ w]

lemma pd2_add {f g : ScalarField} (hf : _root_.ContDiff ℝ 2 f) (hg : _root_.ContDiff ℝ 2 g)
    (u : Spacetime) : pd u (pd u (f + g)) = pd u (pd u f) + pd u (pd u g) := by
  rw [pd_add (differentiable_of_contDiff2 hf) (differentiable_of_contDiff2 hg),
    pd_add (differentiable_pd hf u) (differentiable_pd hg u)]

lemma pd2_smul (c : ℝ) {f : ScalarField} (hf : _root_.ContDiff ℝ 2 f) (u : Spacetime) :
    pd u (pd u (c • f)) = c • pd u (pd u f) := by
  rw [pd_const_smul c (differentiable_of_contDiff2 hf), pd_const_smul c (differentiable_pd hf u)]

lemma box_add (k : ℝ) {f g : ScalarField} (hf : _root_.ContDiff ℝ 2 f)
    (hg : _root_.ContDiff ℝ 2 g) : box k (f + g) = box k f + box k g := by
  simp only [box, dt, dx, dy, dz, pd2_add hf hg, smul_add]
  abel

lemma box_smul (k c : ℝ) {f : ScalarField} (hf : _root_.ContDiff ℝ 2 f) :
    box k (c • f) = c • box k f := by
  simp only [box, dt, dx, dy, dz, pd2_smul c hf, smul_sub, smul_add, smul_comm k c]

/-- Componentwise d'Alembertian of a vector field. -/
def boxV (k : ℝ) (A : VectorField) : VectorField := ⟨box k A.x, box k A.y, box k A.z⟩

/-- `□ (div A + k ∂φ/∂t) = div (□A) + k ∂(□φ)/∂t` for `C³` potentials: the d'Alembertian commutes
with the Lorenz operator. -/
theorem box_lorenz (k : ℝ) {A : VectorField} {φ : ScalarField} (hA : A.ContDiff 3)
    (hφ : _root_.ContDiff ℝ 3 φ) :
    box k (div A + k • dt φ) = div (boxV k A) + k • dt (box k φ) := by
  obtain ⟨hx, hy, hz⟩ := hA
  have c2 : ∀ {f : ScalarField} (_ : _root_.ContDiff ℝ 3 f) (u : Spacetime),
      _root_.ContDiff ℝ 2 (pd u f) := fun h u => contDiff_pd (n := 2) h u
  have hxy : _root_.ContDiff ℝ 2 (pd eX A.x + pd eY A.y) := (c2 hx eX).add (c2 hy eY)
  have hxyz : _root_.ContDiff ℝ 2 (pd eX A.x + pd eY A.y + pd eZ A.z) := hxy.add (c2 hz eZ)
  have hkφ : _root_.ContDiff ℝ 2 (k • pd eT φ) := (c2 hφ eT).const_smul k
  simp only [div, boxV, dt, dx, dy, dz]
  rw [box_add k hxyz hkφ, box_add k hxy (c2 hz eZ), box_add k (c2 hx eX) (c2 hy eY),
    box_smul k k (c2 hφ eT), box_pd k hx eX, box_pd k hy eY, box_pd k hz eZ, box_pd k hφ eT]

/-- **Extended electrodynamics.** If the potentials obey `□φ = ρ/ε₀` and `□A = μ₀ J` with *no*
gauge condition (`1/c² = ε₀ μ₀`), then the scalar field `C = div A + (1/c²) ∂φ/∂t` obeys
`□C = μ₀ (∂ρ/∂t + div J)`: it is sourced only by a violation of charge continuity. -/
theorem box_C_eq_continuity_anomaly {ε₀ μ₀ : ℝ} (hε : ε₀ ≠ 0) {A J : VectorField}
    {φ ρ : ScalarField} (hA : A.ContDiff 3) (hφ : _root_.ContDiff ℝ 3 φ)
    (hρ : Differentiable ℝ ρ) (hJ : J.ContDiff 1)
    (wave_φ : box (ε₀ * μ₀) φ = (1 / ε₀) • ρ) (wave_A : boxV (ε₀ * μ₀) A = μ₀ • J) :
    box (ε₀ * μ₀) (div A + (ε₀ * μ₀) • dt φ) = μ₀ • (dt ρ + div J) := by
  rw [box_lorenz _ hA hφ, wave_A, wave_φ, div_smul μ₀ hJ]
  simp only [dt]
  rw [pd_const_smul (1 / ε₀) hρ]
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Corollary: for a charge-conserving source the scalar field obeys the free wave equation. -/
theorem box_C_eq_zero_of_continuity {ε₀ μ₀ : ℝ} (hε : ε₀ ≠ 0) {A J : VectorField}
    {φ ρ : ScalarField} (hA : A.ContDiff 3) (hφ : _root_.ContDiff ℝ 3 φ)
    (hρ : Differentiable ℝ ρ) (hJ : J.ContDiff 1)
    (wave_φ : box (ε₀ * μ₀) φ = (1 / ε₀) • ρ) (wave_A : boxV (ε₀ * μ₀) A = μ₀ • J)
    (continuity : dt ρ + div J = 0) :
    box (ε₀ * μ₀) (div A + (ε₀ * μ₀) • dt φ) = 0 := by
  rw [box_C_eq_continuity_anomaly hε hA hφ hρ hJ wave_φ wave_A, continuity, smul_zero]

end Maxwell

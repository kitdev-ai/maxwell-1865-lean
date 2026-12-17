import MaxwellLean.Calculus

/-!
# Vector calculus in Maxwell's component form

Vector fields are triples of scalar fields on space-time, matching the way Maxwell writes
every vector quantity through its three components (e.g. `F, G, H` or `α, β, γ`).
We define `curl`, `div`, `grad`, the time derivative of a vector field, and prove
`div (curl A) = 0`, `curl (grad Ψ) = 0` and `curl (∂A/∂t) = ∂(curl A)/∂t` for `C²` fields.
-/

noncomputable section

namespace Maxwell

/-- A (time-dependent) vector field, given by its `x`, `y`, `z` components. -/
@[ext]
structure VectorField where
  /-- `x` component. -/
  x : ScalarField
  /-- `y` component. -/
  y : ScalarField
  /-- `z` component. -/
  z : ScalarField

namespace VectorField

instance : Zero VectorField := ⟨⟨0, 0, 0⟩⟩
instance : Neg VectorField := ⟨fun A => ⟨-A.x, -A.y, -A.z⟩⟩
instance : Add VectorField := ⟨fun A B => ⟨A.x + B.x, A.y + B.y, A.z + B.z⟩⟩
instance : Sub VectorField := ⟨fun A B => ⟨A.x - B.x, A.y - B.y, A.z - B.z⟩⟩
instance : SMul ℝ VectorField := ⟨fun c A => ⟨c • A.x, c • A.y, c • A.z⟩⟩

@[simp] lemma zero_x : (0 : VectorField).x = 0 := rfl
@[simp] lemma zero_y : (0 : VectorField).y = 0 := rfl
@[simp] lemma zero_z : (0 : VectorField).z = 0 := rfl
@[simp] lemma neg_x (A : VectorField) : (-A).x = -A.x := rfl
@[simp] lemma neg_y (A : VectorField) : (-A).y = -A.y := rfl
@[simp] lemma neg_z (A : VectorField) : (-A).z = -A.z := rfl
@[simp] lemma add_x (A B : VectorField) : (A + B).x = A.x + B.x := rfl
@[simp] lemma add_y (A B : VectorField) : (A + B).y = A.y + B.y := rfl
@[simp] lemma add_z (A B : VectorField) : (A + B).z = A.z + B.z := rfl
@[simp] lemma sub_x (A B : VectorField) : (A - B).x = A.x - B.x := rfl
@[simp] lemma sub_y (A B : VectorField) : (A - B).y = A.y - B.y := rfl
@[simp] lemma sub_z (A B : VectorField) : (A - B).z = A.z - B.z := rfl
@[simp] lemma smul_x (c : ℝ) (A : VectorField) : (c • A).x = c • A.x := rfl
@[simp] lemma smul_y (c : ℝ) (A : VectorField) : (c • A).y = c • A.y := rfl
@[simp] lemma smul_z (c : ℝ) (A : VectorField) : (c • A).z = c • A.z := rfl

/-- All three components are `C^n`. -/
def ContDiff (n : WithTop ℕ∞) (A : VectorField) : Prop :=
  _root_.ContDiff ℝ n A.x ∧ _root_.ContDiff ℝ n A.y ∧ _root_.ContDiff ℝ n A.z

end VectorField

/-- Pointwise cross product `u × w` of two vector fields. -/
def cross (u w : VectorField) : VectorField :=
  ⟨u.y * w.z - u.z * w.y, u.z * w.x - u.x * w.z, u.x * w.y - u.y * w.x⟩

/-- `curl A = (dA_z/dy − dA_y/dz, dA_x/dz − dA_z/dx, dA_y/dx − dA_x/dy)`. -/
def curl (A : VectorField) : VectorField :=
  ⟨dy A.z - dz A.y, dz A.x - dx A.z, dx A.y - dy A.x⟩

/-- `div A = dA_x/dx + dA_y/dy + dA_z/dz`. -/
def div (A : VectorField) : ScalarField := dx A.x + dy A.y + dz A.z

/-- `grad Ψ = (dΨ/dx, dΨ/dy, dΨ/dz)`. -/
def grad (Ψ : ScalarField) : VectorField := ⟨dx Ψ, dy Ψ, dz Ψ⟩

/-- Componentwise time derivative `∂A/∂t`. -/
def dtV (A : VectorField) : VectorField := ⟨dt A.x, dt A.y, dt A.z⟩

lemma differentiable_of_contDiff2 {f : ScalarField} (hf : _root_.ContDiff ℝ 2 f) :
    Differentiable ℝ f := hf.differentiable (by norm_num)

lemma differentiable_pd {f : ScalarField} (hf : _root_.ContDiff ℝ 2 f) (v : Spacetime) :
    Differentiable ℝ (pd v f) :=
  (contDiff_pd (n := 1) hf v).differentiable one_ne_zero

/-- The divergence of a curl vanishes: `div (curl A) = 0` for `C²` fields. -/
theorem div_curl {A : VectorField} (hA : A.ContDiff 2) : div (curl A) = 0 := by
  obtain ⟨hx, hy, hz⟩ := hA
  simp only [div, curl, dx, dy, dz]
  rw [pd_sub (differentiable_pd hz _) (differentiable_pd hy _),
    pd_sub (differentiable_pd hx _) (differentiable_pd hz _),
    pd_sub (differentiable_pd hy _) (differentiable_pd hx _),
    pd_comm hz eX eY, pd_comm hy eX eZ, pd_comm hx eY eZ]
  abel

/-- The curl of a gradient vanishes: `curl (grad Ψ) = 0` for `C²` `Ψ`. -/
theorem curl_grad {Ψ : ScalarField} (hΨ : _root_.ContDiff ℝ 2 Ψ) : curl (grad Ψ) = 0 := by
  ext1 <;> simp only [curl, grad, dx, dy, dz, VectorField.zero_x,
    VectorField.zero_y, VectorField.zero_z]
  · rw [pd_comm hΨ eY eZ, sub_self]
  · rw [pd_comm hΨ eZ eX, sub_self]
  · rw [pd_comm hΨ eX eY, sub_self]

/-- Time and space derivatives commute: `curl (∂A/∂t) = ∂(curl A)/∂t` for `C²` fields. -/
theorem curl_dtV {A : VectorField} (hA : A.ContDiff 2) : curl (dtV A) = dtV (curl A) := by
  obtain ⟨hx, hy, hz⟩ := hA
  ext1 <;> simp only [curl, dtV, dx, dy, dz, dt]
  · rw [pd_sub (differentiable_pd hz _) (differentiable_pd hy _), pd_comm hz, pd_comm hy]
  · rw [pd_sub (differentiable_pd hx _) (differentiable_pd hz _), pd_comm hx, pd_comm hz]
  · rw [pd_sub (differentiable_pd hy _) (differentiable_pd hx _), pd_comm hy, pd_comm hx]

/-- `curl` is additive on differentiable fields (here: `curl (A - B) = curl A - curl B`). -/
theorem curl_sub {A B : VectorField} (hA : A.ContDiff 1) (hB : B.ContDiff 1) :
    curl (A - B) = curl A - curl B := by
  obtain ⟨hAx, hAy, hAz⟩ := hA
  obtain ⟨hBx, hBy, hBz⟩ := hB
  have d : ∀ {f : ScalarField}, _root_.ContDiff ℝ 1 f → Differentiable ℝ f :=
    fun h => h.differentiable one_ne_zero
  ext1 <;> simp only [curl, dx, dy, dz, VectorField.sub_x,
    VectorField.sub_y, VectorField.sub_z] <;>
    simp only [pd_sub (d hAz) (d hBz), pd_sub (d hAy) (d hBy), pd_sub (d hAx) (d hBx)] <;>
    abel

end Maxwell

import MaxwellLean.VectorCalculus

/-!
# Further vector-calculus identities

Linearity of `div`, `curl`, `∂/∂t`, `grad`; commutation of `∂/∂t` with `div` and `grad`;
the product rule for the partial-derivative operator `pd`; the dot product;
`div (u × w) = w · curl u − u · curl w`; `∂(u · u)/∂t = 2 u · ∂u/∂t`; and
`curl (curl A) = grad (div A) − ∇²A`.
-/

noncomputable section

namespace Maxwell

variable {f g : ScalarField} {v : Spacetime}

lemma diff1 {f : ScalarField} (h : _root_.ContDiff ℝ 1 f) : Differentiable ℝ f :=
  h.differentiable one_ne_zero

lemma diff_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (f * g) := hf.mul hg

/-- **Product rule** for the partial-derivative operator: `∂(fg) = f ∂g + g ∂f`. -/
lemma pd_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd v (f * g) = f * pd v g + g * pd v f := by
  funext p
  change fderiv ℝ (f * g) p v = f p * fderiv ℝ g p v + g p * fderiv ℝ f p v
  rw [fderiv_mul (hf p) (hg p)]
  simp

lemma pd_add_apply (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : Spacetime) :
    pd v (f + g) p = pd v f p + pd v g p := by rw [pd_add hf hg]; rfl

/-- `div (A + B) = div A + div B`. -/
theorem div_add {A B : VectorField} (hA : A.ContDiff 1) (hB : B.ContDiff 1) :
    div (A + B) = div A + div B := by
  obtain ⟨hAx, hAy, hAz⟩ := hA
  obtain ⟨hBx, hBy, hBz⟩ := hB
  simp only [div, dx, dy, dz, VectorField.add_x, VectorField.add_y, VectorField.add_z,
    pd_add (diff1 hAx) (diff1 hBx), pd_add (diff1 hAy) (diff1 hBy),
    pd_add (diff1 hAz) (diff1 hBz)]
  abel

/-- `div (c • A) = c • div A`. -/
theorem div_smul (c : ℝ) {A : VectorField} (hA : A.ContDiff 1) : div (c • A) = c • div A := by
  obtain ⟨hAx, hAy, hAz⟩ := hA
  simp only [div, dx, dy, dz, VectorField.smul_x, VectorField.smul_y, VectorField.smul_z,
    pd_const_smul c (diff1 hAx), pd_const_smul c (diff1 hAy), pd_const_smul c (diff1 hAz),
    smul_add]

/-- `div (∂D/∂t) = ∂(div D)/∂t` for `C²` fields. -/
theorem div_dtV {D : VectorField} (hD : D.ContDiff 2) : div (dtV D) = dt (div D) := by
  obtain ⟨hx, hy, hz⟩ := hD
  simp only [div, dtV, dt, dx, dy, dz]
  rw [pd_add ((differentiable_pd hx _).add (differentiable_pd hy _)) (differentiable_pd hz _),
    pd_add (differentiable_pd hx _) (differentiable_pd hy _),
    pd_comm hx eT eX, pd_comm hy eT eY, pd_comm hz eT eZ]

lemma dtV_contDiff {D : VectorField} (hD : D.ContDiff 2) : (dtV D).ContDiff 1 :=
  ⟨contDiff_pd (n := 1) hD.1 _, contDiff_pd (n := 1) hD.2.1 _, contDiff_pd (n := 1) hD.2.2 _⟩

lemma VectorField.ContDiff.add {n : WithTop ℕ∞} {A B : VectorField} (hA : A.ContDiff n)
    (hB : B.ContDiff n) : (A + B).ContDiff n :=
  ⟨hA.1.add hB.1, hA.2.1.add hB.2.1, hA.2.2.add hB.2.2⟩

lemma VectorField.ContDiff.sub {n : WithTop ℕ∞} {A B : VectorField} (hA : A.ContDiff n)
    (hB : B.ContDiff n) : (A - B).ContDiff n :=
  ⟨hA.1.sub hB.1, hA.2.1.sub hB.2.1, hA.2.2.sub hB.2.2⟩

lemma VectorField.ContDiff.smul {n : WithTop ℕ∞} (c : ℝ) {A : VectorField}
    (hA : A.ContDiff n) : (c • A).ContDiff n :=
  ⟨hA.1.const_smul c, hA.2.1.const_smul c, hA.2.2.const_smul c⟩

lemma VectorField.ContDiff.of_le {m n : WithTop ℕ∞} {A : VectorField} (hA : A.ContDiff n)
    (h : m ≤ n) : A.ContDiff m :=
  ⟨hA.1.of_le h, hA.2.1.of_le h, hA.2.2.of_le h⟩

lemma VectorField.ContDiff.neg {n : WithTop ℕ∞} {A : VectorField} (hA : A.ContDiff n) :
    (-A).ContDiff n :=
  ⟨hA.1.neg, hA.2.1.neg, hA.2.2.neg⟩

lemma VectorField.contDiff_zero {n : WithTop ℕ∞} : (0 : VectorField).ContDiff n :=
  ⟨contDiff_const, contDiff_const, contDiff_const⟩

/-- `curl (A + B) = curl A + curl B`. -/
theorem curl_add {A B : VectorField} (hA : A.ContDiff 1) (hB : B.ContDiff 1) :
    curl (A + B) = curl A + curl B := by
  obtain ⟨hAx, hAy, hAz⟩ := hA
  obtain ⟨hBx, hBy, hBz⟩ := hB
  ext1 <;> simp only [curl, dx, dy, dz, VectorField.add_x, VectorField.add_y,
    VectorField.add_z, pd_add (diff1 hAz) (diff1 hBz), pd_add (diff1 hAy) (diff1 hBy),
    pd_add (diff1 hAx) (diff1 hBx)] <;> abel

/-- `curl (c • A) = c • curl A`. -/
theorem curl_smul (c : ℝ) {A : VectorField} (hA : A.ContDiff 1) :
    curl (c • A) = c • curl A := by
  obtain ⟨hx, hy, hz⟩ := hA
  ext1 <;> simp only [curl, dx, dy, dz, VectorField.smul_x, VectorField.smul_y,
    VectorField.smul_z, pd_const_smul c (diff1 hx), pd_const_smul c (diff1 hy),
    pd_const_smul c (diff1 hz), smul_sub]

/-- `∂(−A)/∂t = −∂A/∂t`. -/
theorem dtV_neg (A : VectorField) : dtV (-A) = -dtV A := by
  ext1 <;> simp only [dtV, dt, VectorField.neg_x, VectorField.neg_y, VectorField.neg_z, pd_neg]

/-- `curl (−A) = −curl A`. -/
theorem curl_neg (A : VectorField) : curl (-A) = -curl A := by
  ext1 <;> simp only [curl, dx, dy, dz, VectorField.neg_x, VectorField.neg_y,
    VectorField.neg_z, pd_neg] <;> abel

/-- `∂(A + B)/∂t = ∂A/∂t + ∂B/∂t`. -/
theorem dtV_add {A B : VectorField} (hA : A.ContDiff 1) (hB : B.ContDiff 1) :
    dtV (A + B) = dtV A + dtV B := by
  obtain ⟨hAx, hAy, hAz⟩ := hA
  obtain ⟨hBx, hBy, hBz⟩ := hB
  ext1 <;> simp only [dtV, dt, VectorField.add_x, VectorField.add_y, VectorField.add_z,
    pd_add (diff1 hAz) (diff1 hBz), pd_add (diff1 hAy) (diff1 hBy),
    pd_add (diff1 hAx) (diff1 hBx)]

/-- `∂(c • A)/∂t = c • ∂A/∂t`. -/
theorem dtV_smul (c : ℝ) {A : VectorField} (hA : A.ContDiff 1) :
    dtV (c • A) = c • dtV A := by
  obtain ⟨hx, hy, hz⟩ := hA
  ext1 <;> simp only [dtV, dt, VectorField.smul_x, VectorField.smul_y, VectorField.smul_z,
    pd_const_smul c (diff1 hx), pd_const_smul c (diff1 hy), pd_const_smul c (diff1 hz)]

lemma grad_contDiff {χ : ScalarField} (h : _root_.ContDiff ℝ 2 χ) : (grad χ).ContDiff 1 :=
  ⟨contDiff_pd (n := 1) h _, contDiff_pd (n := 1) h _, contDiff_pd (n := 1) h _⟩

/-- `∂(∇χ)/∂t = ∇(∂χ/∂t)` for `C²` `χ`. -/
theorem dtV_grad {χ : ScalarField} (h : _root_.ContDiff ℝ 2 χ) :
    dtV (grad χ) = grad (dt χ) := by
  ext1 <;> simp only [dtV, grad, dt, dx, dy, dz]
  · rw [pd_comm h eT eX]
  · rw [pd_comm h eT eY]
  · rw [pd_comm h eT eZ]

/-- `∇(f − g) = ∇f − ∇g`. -/
theorem grad_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    grad (f - g) = grad f - grad g := by
  ext1 <;> simp only [grad, dx, dy, dz, VectorField.sub_x, VectorField.sub_y,
    VectorField.sub_z, pd_sub hf hg]

@[simp] lemma grad_zero : grad 0 = 0 := by
  ext1 <;> simp [grad]

@[simp] lemma VectorField.zero_add' (A : VectorField) : 0 + A = A := by
  ext1 <;> simp

/-! ### Dot product, energy flux -/

/-- Pointwise dot product `u · w`. -/
def dot (u w : VectorField) : ScalarField := u.x * w.x + u.y * w.y + u.z * w.z

/-- **`div (u × w) = w · curl u − u · curl w`** for `C¹` fields (product rule). -/
theorem div_cross {u w : VectorField} (hu : u.ContDiff 1) (hw : w.ContDiff 1) :
    div (cross u w) = dot w (curl u) - dot u (curl w) := by
  obtain ⟨ux, uy, uz⟩ := hu
  obtain ⟨wx, wy, wz⟩ := hw
  replace ux := diff1 ux; replace uy := diff1 uy; replace uz := diff1 uz
  replace wx := diff1 wx; replace wy := diff1 wy; replace wz := diff1 wz
  simp only [div, cross, dot, curl, dx, dy, dz]
  rw [pd_sub (diff_mul uy wz) (diff_mul uz wy), pd_sub (diff_mul uz wx) (diff_mul ux wz),
    pd_sub (diff_mul ux wy) (diff_mul uy wx), pd_mul uy wz, pd_mul uz wy, pd_mul uz wx,
    pd_mul ux wz, pd_mul ux wy, pd_mul uy wx]
  ring

/-- `∂(u · u)/∂t = 2 u · ∂u/∂t` for `C¹` fields. -/
theorem dt_dot_self {u : VectorField} (hu : u.ContDiff 1) :
    dt (dot u u) = (2 : ℝ) • dot u (dtV u) := by
  obtain ⟨ux, uy, uz⟩ := hu
  replace ux := diff1 ux; replace uy := diff1 uy; replace uz := diff1 uz
  simp only [dot, dtV, dt]
  rw [pd_add ((diff_mul ux ux).add (diff_mul uy uy)) (diff_mul uz uz),
    pd_add (diff_mul ux ux) (diff_mul uy uy), pd_mul ux ux, pd_mul uy uy, pd_mul uz uz]
  funext p
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### The Laplacian and `curl curl` -/

/-- Laplacian `∇²f = d²f/dx² + d²f/dy² + d²f/dz²`. -/
def lap (f : ScalarField) : ScalarField := dx (dx f) + dy (dy f) + dz (dz f)

/-- Componentwise Laplacian of a vector field. -/
def lapV (A : VectorField) : VectorField := ⟨lap A.x, lap A.y, lap A.z⟩

/-- **`curl (curl A) = grad (div A) − ∇²A`** for `C²` fields. -/
theorem curl_curl {A : VectorField} (hA : A.ContDiff 2) :
    curl (curl A) = grad (div A) - lapV A := by
  obtain ⟨hx, hy, hz⟩ := hA
  have d := fun {f : ScalarField} (h : _root_.ContDiff ℝ 2 f) (e : Spacetime) =>
    differentiable_pd h e
  ext1 <;> simp only [curl, grad, div, lapV, lap, dx, dy, dz, VectorField.sub_x,
    VectorField.sub_y, VectorField.sub_z]
  · rw [pd_sub (d hy eX) (d hx eY), pd_sub (d hx eZ) (d hz eX),
      pd_add ((d hx eX).add (d hy eY)) (d hz eZ), pd_add (d hx eX) (d hy eY),
      pd_comm hy eY eX, pd_comm hz eZ eX]
    abel
  · rw [pd_sub (d hz eY) (d hy eZ), pd_sub (d hy eX) (d hx eY),
      pd_add ((d hx eX).add (d hy eY)) (d hz eZ), pd_add (d hx eX) (d hy eY),
      pd_comm hz eZ eY, pd_comm hx eX eY]
    abel
  · rw [pd_sub (d hx eZ) (d hz eX), pd_sub (d hz eY) (d hy eZ),
      pd_add ((d hx eX).add (d hy eY)) (d hz eZ), pd_add (d hx eX) (d hy eY),
      pd_comm hx eX eZ, pd_comm hy eY eZ]
    abel

end Maxwell

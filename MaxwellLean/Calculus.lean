import Mathlib

/-!
# Partial derivatives on space-time

We work on space-time `ℝ × ℝ × ℝ × ℝ`, a point being `(t, x, y, z)`, following Maxwell's
notation in *A Dynamical Theory of the Electromagnetic Field* (1865).
-/

noncomputable section

namespace Maxwell

/-- Space-time points `(t, x, y, z)`. -/
abbrev Spacetime := ℝ × ℝ × ℝ × ℝ

/-- A scalar field on space-time, e.g. Maxwell's electric potential `Ψ`. -/
abbrev ScalarField := Spacetime → ℝ

/-- Directional derivative of a scalar field along a fixed space-time vector `v`. -/
def pd (v : Spacetime) (f : ScalarField) : ScalarField := fun p => fderiv ℝ f p v

/-- Unit vector in the time direction. -/
def eT : Spacetime := (1, 0, 0, 0)
/-- Unit vector in the `x` direction. -/
def eX : Spacetime := (0, 1, 0, 0)
/-- Unit vector in the `y` direction. -/
def eY : Spacetime := (0, 0, 1, 0)
/-- Unit vector in the `z` direction. -/
def eZ : Spacetime := (0, 0, 0, 1)

/-- Maxwell's `d/dt`. -/
abbrev dt : ScalarField → ScalarField := pd eT
/-- Maxwell's `d/dx`. -/
abbrev dx : ScalarField → ScalarField := pd eX
/-- Maxwell's `d/dy`. -/
abbrev dy : ScalarField → ScalarField := pd eY
/-- Maxwell's `d/dz`. -/
abbrev dz : ScalarField → ScalarField := pd eZ

variable {f g : ScalarField} {v w : Spacetime}

/-- A partial derivative of a `C^(n+1)` field is `C^n`. -/
lemma contDiff_pd {n : ℕ} (hf : ContDiff ℝ (n + 1) f) (v : Spacetime) :
    ContDiff ℝ n (pd v f) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

@[simp] lemma pd_zero : pd v 0 = 0 := by
  funext p
  change fderiv ℝ (fun _ => (0 : ℝ)) p v = 0
  simp

lemma pd_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd v (f + g) = pd v f + pd v g := by
  funext p
  simp [pd, fderiv_add (hf p) (hg p)]

lemma pd_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd v (f - g) = pd v f - pd v g := by
  funext p
  simp [pd, fderiv_sub (hf p) (hg p)]

lemma pd_neg : pd v (-f) = -pd v f := by
  funext p
  change fderiv ℝ (fun y => -f y) p v = -(fderiv ℝ f p v)
  simp

lemma pd_const_smul (c : ℝ) (hf : Differentiable ℝ f) : pd v (c • f) = c • pd v f := by
  funext p
  simp [pd, fderiv_const_smul (hf p)]

/-- Mixed partial derivatives commute for `C²` fields (Schwarz/Clairaut), via Mathlib's
`ContDiffAt.isSymmSndFDerivAt`. -/
lemma pd_comm (hf : ContDiff ℝ 2 f) (v w : Spacetime) :
    pd v (pd w f) = pd w (pd v f) := by
  funext p
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have key : ∀ u u' : Spacetime, pd u (pd u' f) p = fderiv ℝ (fderiv ℝ f) p u u' := by
    intro u u'
    change fderiv ℝ (fun y => fderiv ℝ f y u') p u = _
    rw [fderiv_clm_apply (hdf p) (differentiableAt_const u')]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

end Maxwell

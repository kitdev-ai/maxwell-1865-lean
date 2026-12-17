import MaxwellLean.VectorCalculus

/-!
# Maxwell's 1865 equations (B) and (D)

From J. C. Maxwell, *A Dynamical Theory of the Electromagnetic Field* (1865), Part III,
"General equations of the electromagnetic field". We keep Maxwell's letters:

* `F, G, H`  — components of the *electromagnetic momentum* (the modern vector potential `A`);
* `α, β, γ`  — components of the *magnetic force* (magnetic intensity `H`);
* `μ`        — the coefficient of magnetic induction (taken constant);
* `μα, μβ, μγ` — the *magnetic induction* (modern `B`);
* `P, Q, R`  — components of the *electromotive force* (modern `E`);
* `Ψ`        — the *electric potential*;
* `vx, vy, vz` — velocity `dx/dt, dy/dt, dz/dt` of the conductor at the point considered.

Equations (B), *equations of magnetic force*:
`μα = dH/dy − dG/dz`, `μβ = dF/dz − dH/dx`, `μγ = dG/dx − dF/dy`.

Equations (D), *equations of electromotive force*:
`P = μ(γ dy/dt − β dz/dt) − dF/dt − dΨ/dx`,
`Q = μ(α dz/dt − γ dx/dt) − dG/dt − dΨ/dy`,
`R = μ(β dx/dt − α dy/dt) − dH/dt − dΨ/dz`.

From these we derive `div B = 0` (`Maxwell1865.div_magneticInduction`) and Faraday's law
`curl E = −∂B/∂t` for a body at rest (`Maxwell1865.faraday`), together with its
moving-conductor form `curl E = curl (v × B) − ∂B/∂t` (`Maxwell1865.faraday_moving`).
-/

noncomputable section

namespace Maxwell

/-- The quantities of Maxwell's 1865 paper entering equations (B) and (D), together with
those equations as hypotheses. All quantities are functions of `(t, x, y, z)`. -/
structure Maxwell1865 where
  /-- Coefficient of magnetic induction (constant). -/
  μ : ℝ
  /-- Electromagnetic momentum, `x` component. -/
  F : ScalarField
  /-- Electromagnetic momentum, `y` component. -/
  G : ScalarField
  /-- Electromagnetic momentum, `z` component. -/
  H : ScalarField
  /-- Magnetic force, `x` component. -/
  α : ScalarField
  /-- Magnetic force, `y` component. -/
  β : ScalarField
  /-- Magnetic force, `z` component. -/
  γ : ScalarField
  /-- Electromotive force, `x` component. -/
  P : ScalarField
  /-- Electromotive force, `y` component. -/
  Q : ScalarField
  /-- Electromotive force, `z` component. -/
  R : ScalarField
  /-- Electric potential. -/
  Ψ : ScalarField
  /-- Velocity of the conductor, `dx/dt`. -/
  vx : ScalarField
  /-- Velocity of the conductor, `dy/dt`. -/
  vy : ScalarField
  /-- Velocity of the conductor, `dz/dt`. -/
  vz : ScalarField
  /-- Regularity (modelling assumption, not in Maxwell): the electromagnetic momentum is `C²`. -/
  F_smooth : ContDiff ℝ 2 F
  /-- Regularity of `G`. -/
  G_smooth : ContDiff ℝ 2 G
  /-- Regularity of `H`. -/
  H_smooth : ContDiff ℝ 2 H
  /-- Regularity (modelling assumption): the electric potential is `C²`. -/
  Ψ_smooth : ContDiff ℝ 2 Ψ
  /-- Equation (B), first line: `μα = dH/dy − dG/dz`. -/
  eqB_α : ∀ p, μ * α p = dy H p - dz G p
  /-- Equation (B), second line: `μβ = dF/dz − dH/dx`. -/
  eqB_β : ∀ p, μ * β p = dz F p - dx H p
  /-- Equation (B), third line: `μγ = dG/dx − dF/dy`. -/
  eqB_γ : ∀ p, μ * γ p = dx G p - dy F p
  /-- Equation (D), first line: `P = μ(γ dy/dt − β dz/dt) − dF/dt − dΨ/dx`. -/
  eqD_P : ∀ p, P p = μ * (γ p * vy p - β p * vz p) - dt F p - dx Ψ p
  /-- Equation (D), second line: `Q = μ(α dz/dt − γ dx/dt) − dG/dt − dΨ/dy`. -/
  eqD_Q : ∀ p, Q p = μ * (α p * vz p - γ p * vx p) - dt G p - dy Ψ p
  /-- Equation (D), third line: `R = μ(β dx/dt − α dy/dt) − dH/dt − dΨ/dz`. -/
  eqD_R : ∀ p, R p = μ * (β p * vx p - α p * vy p) - dt H p - dz Ψ p

namespace Maxwell1865

variable (M : Maxwell1865)

/-- Electromagnetic momentum `(F, G, H)` (modern vector potential `A`). -/
def A : VectorField := ⟨M.F, M.G, M.H⟩

/-- Magnetic induction `(μα, μβ, μγ)` (modern `B = μH`). -/
def B : VectorField := ⟨M.μ • M.α, M.μ • M.β, M.μ • M.γ⟩

/-- Electromotive force `(P, Q, R)` (modern `E`). -/
def E : VectorField := ⟨M.P, M.Q, M.R⟩

/-- Velocity `(dx/dt, dy/dt, dz/dt)` of the conductor. -/
def v : VectorField := ⟨M.vx, M.vy, M.vz⟩

lemma A_smooth : M.A.ContDiff 2 := ⟨M.F_smooth, M.G_smooth, M.H_smooth⟩

/-- Equations (B) in vector form: `μH = curl A`. -/
theorem B_eq_curl_A : M.B = curl M.A := by
  ext p
  · simpa [B, A, curl] using M.eqB_α p
  · simpa [B, A, curl] using M.eqB_β p
  · simpa [B, A, curl] using M.eqB_γ p

/-- **No magnetic monopoles**: `div (μH) = 0`, i.e. `d(μα)/dx + d(μβ)/dy + d(μγ)/dz = 0`. -/
theorem div_magneticInduction : div M.B = 0 := by
  rw [B_eq_curl_A]
  exact div_curl M.A_smooth

/-- Equations (D) in vector form: `E = v × μH − ∂A/∂t − ∇Ψ`. -/
theorem E_eq : M.E = cross M.v M.B - dtV M.A - grad M.Ψ := by
  ext p
  · simp only [E, VectorField.sub_x, Pi.sub_apply, cross, v, B, dtV, A, grad, M.eqD_P p,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [E, VectorField.sub_y, Pi.sub_apply, cross, v, B, dtV, A, grad, M.eqD_Q p,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [E, VectorField.sub_z, Pi.sub_apply, cross, v, B, dtV, A, grad, M.eqD_R p,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma B_smooth : M.B.ContDiff 1 := by
  rw [B_eq_curl_A]
  have h := fun (f : ScalarField) (hf : ContDiff ℝ 2 f) (e : Spacetime) =>
    contDiff_pd (n := 1) hf e
  exact ⟨(h _ M.H_smooth _).sub (h _ M.G_smooth _), (h _ M.F_smooth _).sub (h _ M.H_smooth _),
    (h _ M.G_smooth _).sub (h _ M.F_smooth _)⟩

/-- **Faraday's law for a moving conductor**, derived from (B) and (D):
`curl E = curl (v × μH) − ∂(μH)/∂t`, assuming the velocity field is `C¹`. -/
theorem faraday_moving (hv : M.v.ContDiff 1) :
    curl M.E = curl (cross M.v M.B) - dtV M.B := by
  obtain ⟨hvx, hvy, hvz⟩ := hv
  obtain ⟨hBx, hBy, hBz⟩ := M.B_smooth
  have hcross : (cross M.v M.B).ContDiff 1 :=
    ⟨(hvy.mul hBz).sub (hvz.mul hBy), (hvz.mul hBx).sub (hvx.mul hBz),
      (hvx.mul hBy).sub (hvy.mul hBx)⟩
  have hdtA : (dtV M.A).ContDiff 1 :=
    ⟨contDiff_pd (n := 1) M.F_smooth _, contDiff_pd (n := 1) M.G_smooth _,
      contDiff_pd (n := 1) M.H_smooth _⟩
  have hgrad : (grad M.Ψ).ContDiff 1 :=
    ⟨contDiff_pd (n := 1) M.Ψ_smooth _, contDiff_pd (n := 1) M.Ψ_smooth _,
      contDiff_pd (n := 1) M.Ψ_smooth _⟩
  have hdiff : (cross M.v M.B - dtV M.A).ContDiff 1 :=
    ⟨hcross.1.sub hdtA.1, hcross.2.1.sub hdtA.2.1, hcross.2.2.sub hdtA.2.2⟩
  rw [E_eq, curl_sub hdiff hgrad, curl_sub hcross hdtA, curl_grad M.Ψ_smooth,
    curl_dtV M.A_smooth, ← B_eq_curl_A]
  ext1 <;> simp

/-- **Faraday's law** (body at rest, `dx/dt = dy/dt = dz/dt = 0`), derived from (B) and (D):
`curl E = −∂(μH)/∂t`. -/
theorem faraday (hrest : M.v = 0) : curl M.E = -dtV M.B := by
  have hv : M.v.ContDiff 1 := by
    rw [hrest]; exact ⟨contDiff_const, contDiff_const, contDiff_const⟩
  rw [M.faraday_moving hv, hrest]
  have h0 : curl (cross 0 M.B) = 0 := by
    ext1 <;> simp [curl, cross]
  rw [h0]
  ext1 <;> simp

/-- Faraday's law in Maxwell's component form (body at rest):
`dR/dy − dQ/dz = −d(μα)/dt`, `dP/dz − dR/dx = −d(μβ)/dt`, `dQ/dx − dP/dy = −d(μγ)/dt`. -/
theorem faraday_components (hrest : M.v = 0) :
    dy M.R - dz M.Q = -dt (M.μ • M.α) ∧
    dz M.P - dx M.R = -dt (M.μ • M.β) ∧
    dx M.Q - dy M.P = -dt (M.μ • M.γ) := by
  have h := M.faraday hrest
  exact ⟨congrArg VectorField.x h, congrArg VectorField.y h, congrArg VectorField.z h⟩

end Maxwell1865

end Maxwell

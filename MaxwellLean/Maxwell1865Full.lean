import MaxwellLean.VectorIdentities
import MaxwellLean.Maxwell1865

/-!
# All twenty of Maxwell's 1865 equations, groups (A)–(H)

J. C. Maxwell, *A Dynamical Theory of the Electromagnetic Field*, Phil. Trans. R. Soc. 155
(1865), Part III, §§ 54–70, "General equations of the electromagnetic field".
The component equations below were transcribed from the Wikisource text of the paper and then
checked sign by sign against page scans of the 1865 Phil. Trans. printing: all twenty match
the print, including the signs of (F) and (G) on p. 485 (`docs/scans-1865/VERDICT.md`).

Maxwell's letters (in addition to those of `Maxwell1865`):

* `p, q, r`    — the *currents of conduction* (modern conduction current `J`);
* `p', q', r'` — the *total currents* (conduction plus displacement);
* `f, g, h`    — the *electric displacements* (modern `D`, up to units);
* `e`          — the *quantity of free electricity* per unit volume (modern charge density);
* `k`          — the *coefficient of "electric elasticity"* of the medium (taken constant);
* `ρ`          — the *specific resistance* of the medium (taken constant). Not a charge
  density: Maxwell's free electricity is `e`.

The twenty equations (three per vector group, one per scalar group):

* (A) total currents: `p' = p + df/dt`, `q' = q + dg/dt`, `r' = r + dh/dt`;
* (B) magnetic force: `μα = dH/dy − dG/dz`, … (in `Maxwell1865`);
* (C) currents: `dγ/dy − dβ/dz = 4π p'`, `dα/dz − dγ/dx = 4π q'`, `dβ/dx − dα/dy = 4π r'`;
* (D) electromotive force: `P = μ(γ dy/dt − β dz/dt) − dF/dt − dΨ/dx`, … (in `Maxwell1865`);
* (E) electric elasticity: `P = k f`, `Q = k g`, `R = k h`;
* (F) electric resistance: `P = −ρ p`, `Q = −ρ q`, `R = −ρ r` (sign as printed);
* (G) free electricity: `e + df/dx + dg/dy + dh/dz = 0`;
* (H) continuity: `de/dt + dp/dx + dq/dy + dr/dz = 0`.

`MaxwellAF` holds (A)–(F) (18 equations). `Maxwell1865Full` adds (G), (H) with the 1865 signs
(all 20 equations). `Maxwell1873` instead adds the *Treatise* (1873) sign `e = div D` for (G)
and omits (H), which then becomes a theorem (`Maxwell1873.eqH`).
-/

noncomputable section

namespace Maxwell

open Real

/-- Maxwell's quantities and equations (A)–(F); (B), (D) are inherited from `Maxwell1865`. -/
structure MaxwellAF extends Maxwell1865 where
  /-- Coefficient of electric elasticity `k` (constant). -/
  k : ℝ
  /-- Specific resistance `ρ` (constant). -/
  ρ : ℝ
  /-- Current of conduction, `x` component `p`. -/
  p : ScalarField
  /-- Current of conduction, `y` component `q`. -/
  q : ScalarField
  /-- Current of conduction, `z` component `r`. -/
  r : ScalarField
  /-- Total current, `x` component `p'`. -/
  p' : ScalarField
  /-- Total current, `y` component `q'`. -/
  q' : ScalarField
  /-- Total current, `z` component `r'`. -/
  r' : ScalarField
  /-- Electric displacement, `x` component `f`. -/
  f : ScalarField
  /-- Electric displacement, `y` component `g`. -/
  g : ScalarField
  /-- Electric displacement, `z` component `h`. -/
  h : ScalarField
  /-- Quantity of free electricity `e`. -/
  e : ScalarField
  /-- (A) `p' = p + df/dt`. -/
  eqA_p : ∀ X, p' X = p X + dt f X
  /-- (A) `q' = q + dg/dt`. -/
  eqA_q : ∀ X, q' X = q X + dt g X
  /-- (A) `r' = r + dh/dt`. -/
  eqA_r : ∀ X, r' X = r X + dt h X
  /-- (C) `dγ/dy − dβ/dz = 4π p'`. -/
  eqC_p : ∀ X, dy γ X - dz β X = 4 * π * p' X
  /-- (C) `dα/dz − dγ/dx = 4π q'`. -/
  eqC_q : ∀ X, dz α X - dx γ X = 4 * π * q' X
  /-- (C) `dβ/dx − dα/dy = 4π r'`. -/
  eqC_r : ∀ X, dx β X - dy α X = 4 * π * r' X
  /-- (E) `P = k f`. -/
  eqE_P : ∀ X, P X = k * f X
  /-- (E) `Q = k g`. -/
  eqE_Q : ∀ X, Q X = k * g X
  /-- (E) `R = k h`. -/
  eqE_R : ∀ X, R X = k * h X
  /-- (F) `P = −ρ p` (sign as printed). -/
  eqF_P : ∀ X, P X = -(ρ * p X)
  /-- (F) `Q = −ρ q`. -/
  eqF_Q : ∀ X, Q X = -(ρ * q X)
  /-- (F) `R = −ρ r`. -/
  eqF_R : ∀ X, R X = -(ρ * r X)

/-- **All twenty equations of 1865**: (A)–(F) plus (G), (H) with the 1865 signs. -/
structure Maxwell1865Full extends MaxwellAF where
  /-- (G) `e + df/dx + dg/dy + dh/dz = 0`. -/
  eqG : ∀ X, e X + dx f X + dy g X + dz h X = 0
  /-- (H) `de/dt + dp/dx + dq/dy + dr/dz = 0`. -/
  eqH : ∀ X, dt e X + dx p X + dy q X + dz r X = 0

/-- The *corrected* system: (A)–(F) with the Treatise (1873) sign `e = df/dx + dg/dy + dh/dz`
for (G). Equation (H) is then derivable (`Maxwell1873.eqH`), so it is not a field. -/
structure Maxwell1873 extends MaxwellAF where
  /-- (G), 1873 sign: `e = df/dx + dg/dy + dh/dz`. -/
  eqG' : ∀ X, e X = dx f X + dy g X + dz h X

namespace MaxwellAF

variable (M : MaxwellAF)

/-- Magnetic force `(α, β, γ)` (modern `H`). -/
def Hv : VectorField := ⟨M.α, M.β, M.γ⟩
/-- Electric displacement `(f, g, h)` (modern `D`). -/
def D : VectorField := ⟨M.f, M.g, M.h⟩
/-- Current of conduction `(p, q, r)` (modern `J`). -/
def J : VectorField := ⟨M.p, M.q, M.r⟩
/-- Total current `(p', q', r')`. -/
def Jtot : VectorField := ⟨M.p', M.q', M.r'⟩

lemma B_eq_smul_Hv : M.B = M.μ • M.Hv := rfl

/-- (A) in vector form: total current = conduction current + `∂D/∂t`. -/
theorem eqA_vec : M.Jtot = M.J + dtV M.D := by
  ext X
  · exact M.eqA_p X
  · exact M.eqA_q X
  · exact M.eqA_r X

/-- (C) in vector form: `curl H = 4π J_total`. -/
theorem eqC_vec : curl M.Hv = (4 * π) • M.Jtot := by
  ext X
  · simpa [curl, Hv, Jtot, mul_assoc] using M.eqC_p X
  · simpa [curl, Hv, Jtot, mul_assoc] using M.eqC_q X
  · simpa [curl, Hv, Jtot, mul_assoc] using M.eqC_r X

/-- (A) + (C): **Ampère–Maxwell law** `curl H = 4π (J + ∂D/∂t)`. -/
theorem ampere_maxwell : curl M.Hv = (4 * π) • (M.J + dtV M.D) := by
  rw [eqC_vec, eqA_vec]

/-- (E) in vector form: `E = k D`. -/
theorem eqE_vec : M.E = M.k • M.D := by
  ext X
  · exact M.eqE_P X
  · exact M.eqE_Q X
  · exact M.eqE_R X

/-- (F) in vector form: `E = −ρ J` (sign as printed). -/
theorem eqF_vec : M.E = (-M.ρ) • M.J := by
  ext X
  · simpa [Maxwell1865.E, J] using M.eqF_P X
  · simpa [Maxwell1865.E, J] using M.eqF_Q X
  · simpa [Maxwell1865.E, J] using M.eqF_R X

/-- Consequence of (A) and (C) alone: `div J + ∂(div D)/∂t = 0`. -/
theorem div_J_add_dt_div_D (hH : M.Hv.ContDiff 2) (hD : M.D.ContDiff 2)
    (hJ : M.J.ContDiff 1) : div M.J + dt (div M.D) = 0 := by
  have h1 : div (curl M.Hv) = 0 := div_curl hH
  rw [ampere_maxwell, div_smul _ (hJ.add (dtV_contDiff hD)), div_add hJ (dtV_contDiff hD),
    div_dtV hD] at h1
  funext X
  have h2 := congrFun h1 X
  have hπ : (4 * π) ≠ 0 := by positivity
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at h2 ⊢
  exact (mul_eq_zero.mp h2).resolve_left hπ

/-! ### Regularity at rest -/

lemma vx_eq_zero (hrest : M.v = 0) : M.vx = 0 := congrArg VectorField.x hrest
lemma vy_eq_zero (hrest : M.v = 0) : M.vy = 0 := congrArg VectorField.y hrest
lemma vz_eq_zero (hrest : M.v = 0) : M.vz = 0 := congrArg VectorField.z hrest

/-- (D) for a medium at rest: `E = −∂A/∂t − ∇Ψ`. -/
theorem E_rest (hrest : M.v = 0) : M.E = -(dtV M.A + grad M.Ψ) := by
  ext X <;> simp [Maxwell1865.E, Maxwell1865.A, dtV, grad, M.eqD_P X, M.eqD_Q X, M.eqD_R X,
    M.vx_eq_zero hrest, M.vy_eq_zero hrest, M.vz_eq_zero hrest] <;> ring

lemma E_contDiff {n : ℕ} (hrest : M.v = 0) (hA : M.A.ContDiff (n + 1))
    (hΨ : _root_.ContDiff ℝ (n + 1) M.Ψ) : M.E.ContDiff n := by
  rw [M.E_rest hrest]
  exact (VectorField.ContDiff.add ⟨contDiff_pd hA.1 _, contDiff_pd hA.2.1 _, contDiff_pd hA.2.2 _⟩
    ⟨contDiff_pd hΨ _, contDiff_pd hΨ _, contDiff_pd hΨ _⟩).neg

lemma E_smooth (hrest : M.v = 0) : M.E.ContDiff 1 :=
  M.E_contDiff (n := 1) hrest M.A_smooth M.Ψ_smooth

/-- With `k ≠ 0`, (E) gives `D = E / k`. -/
lemma D_eq (hk : M.k ≠ 0) : M.D = M.k⁻¹ • M.E := by
  rw [eqE_vec]
  ext X <;> simp [hk]

lemma D_smooth (hrest : M.v = 0) (hk : M.k ≠ 0) : M.D.ContDiff 1 := by
  rw [M.D_eq hk]; exact (M.E_smooth hrest).smul _

/-- With `μ ≠ 0`, (B) gives `H = μ⁻¹ curl A`. -/
lemma Hv_eq (hμ : M.μ ≠ 0) : M.Hv = M.μ⁻¹ • curl M.A := by
  rw [← Maxwell1865.B_eq_curl_A, B_eq_smul_Hv]
  ext X <;> simp [hμ]

lemma curlA_contDiff {n : ℕ} (hA : M.A.ContDiff (n + 1)) : (curl M.A).ContDiff n :=
  ⟨(contDiff_pd hA.2.2 _).sub (contDiff_pd hA.2.1 _),
    (contDiff_pd hA.1 _).sub (contDiff_pd hA.2.2 _),
    (contDiff_pd hA.2.1 _).sub (contDiff_pd hA.1 _)⟩

lemma Hv_smooth (hμ : M.μ ≠ 0) : M.Hv.ContDiff 1 := by
  rw [M.Hv_eq hμ]; exact (M.curlA_contDiff (n := 1) M.A_smooth).smul _

/-- Faraday's law in terms of the magnetic force: `curl E = −μ ∂H/∂t` (at rest, `μ ≠ 0`). -/
theorem faraday_H (hrest : M.v = 0) (hμ : M.μ ≠ 0) : curl M.E = -(M.μ • dtV M.Hv) := by
  rw [M.faraday hrest, B_eq_smul_Hv, dtV_smul _ (M.Hv_smooth hμ)]

/-! ### Poynting's theorem -/

/-- **Poynting's energy theorem**, derived from (A)–(E) for a medium at rest with constant
`μ`, `k` (and `μ ≠ 0`, `k ≠ 0`):
`∂/∂t [μ H²/8π + k D²/2] + (1/4π) div (E × H) = −E · J`. -/
theorem poynting (hrest : M.v = 0) (hμ : M.μ ≠ 0) (hk : M.k ≠ 0) :
    dt ((M.μ / (8 * π)) • dot M.Hv M.Hv + (M.k / 2) • dot M.D M.D)
      + (1 / (4 * π)) • div (cross M.E M.Hv) = -dot M.E M.J := by
  have hH := M.Hv_smooth hμ
  have hE := M.E_smooth hrest
  have hD := M.D_smooth hrest hk
  have dd : ∀ {u : VectorField}, u.ContDiff 1 → Differentiable ℝ (dot u u) := fun hu =>
    ((diff_mul (diff1 hu.1) (diff1 hu.1)).add (diff_mul (diff1 hu.2.1) (diff1 hu.2.1))).add
      (diff_mul (diff1 hu.2.2) (diff1 hu.2.2))
  have far := M.faraday_H hrest hμ
  have amp := M.ampere_maxwell
  have hEk := M.eqE_vec
  simp only [dt] at *
  rw [pd_add ((dd hH).const_smul _) ((dd hD).const_smul _), pd_const_smul _ (dd hH),
    pd_const_smul _ (dd hD), show pd eT (dot M.Hv M.Hv) = _ from dt_dot_self hH,
    show pd eT (dot M.D M.D) = _ from dt_dot_self hD, div_cross hE hH, far, amp]
  funext X
  have ex := congrArg (fun V => VectorField.x V X) hEk
  have ey := congrArg (fun V => VectorField.y V X) hEk
  have ez := congrArg (fun V => VectorField.z V X) hEk
  simp only [VectorField.smul_x, VectorField.smul_y, VectorField.smul_z, Pi.smul_apply,
    smul_eq_mul] at ex ey ez
  simp only [dot, dtV, dt, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul, VectorField.smul_x, VectorField.smul_y, VectorField.smul_z,
    VectorField.add_x, VectorField.add_y, VectorField.add_z, VectorField.neg_x,
    VectorField.neg_y, VectorField.neg_z]
  rw [ex, ey, ez]
  field_simp
  ring

/-! ### Electromagnetic waves -/

/-- `div H = 0` (from (B), for `μ ≠ 0`). -/
theorem div_Hv (hμ : M.μ ≠ 0) : div M.Hv = 0 := by
  rw [M.Hv_eq hμ, div_smul _ (M.curlA_contDiff (n := 1) M.A_smooth), div_curl M.A_smooth,
    smul_zero]

/-- **Wave equation for the magnetic force.** In a non-conducting medium (`J = 0`) at rest,
with constant `μ ≠ 0`, `k ≠ 0` and `C³` potentials, equations (A)–(E) give
`∇²H = (4πμ/k) ∂²H/∂t²`: waves travelling with speed `V = √(k / 4πμ)` (Maxwell's
`V² = k/4πμ`, Part VI). -/
theorem wave_H (hrest : M.v = 0) (hμ : M.μ ≠ 0) (hk : M.k ≠ 0) (hA : M.A.ContDiff 3)
    (hΨ : _root_.ContDiff ℝ 3 M.Ψ) (hJ : M.J = 0) :
    lapV M.Hv = (4 * π * M.μ / M.k) • dtV (dtV M.Hv) := by
  have hH2 : M.Hv.ContDiff 2 := by
    rw [M.Hv_eq hμ]; exact (M.curlA_contDiff (n := 2) hA).smul _
  have hE2 : M.E.ContDiff 2 := M.E_contDiff (n := 2) hrest hA hΨ
  have hdtE : (dtV (M.k⁻¹ • M.E)).ContDiff 1 := dtV_contDiff (hE2.smul _)
  have hdH : (dtV M.Hv).ContDiff 1 := dtV_contDiff hH2
  have key : curl (curl M.Hv) = (4 * π) • (M.k⁻¹ • dtV (-(M.μ • dtV M.Hv))) := by
    rw [M.ampere_maxwell, hJ, VectorField.zero_add', M.D_eq hk, curl_smul _ hdtE,
      curl_dtV (hE2.smul _), curl_smul _ (hE2.of_le (by norm_num)), M.faraday_H hrest hμ,
      dtV_smul _ ((hdH.smul _).neg)]
  rw [dtV_neg, dtV_smul _ hdH] at key
  have cc := curl_curl hH2
  rw [key, M.div_Hv hμ, grad_zero] at cc
  have hπ : π ≠ 0 := pi_ne_zero
  ext X
  · have := congrArg (fun V => VectorField.x V X) cc
    simp only [VectorField.smul_x, VectorField.neg_x, VectorField.sub_x, VectorField.zero_x,
      Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at this ⊢
    field_simp at this ⊢
    linarith
  · have := congrArg (fun V => VectorField.y V X) cc
    simp only [VectorField.smul_y, VectorField.neg_y, VectorField.sub_y, VectorField.zero_y,
      Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at this ⊢
    field_simp at this ⊢
    linarith
  · have := congrArg (fun V => VectorField.z V X) cc
    simp only [VectorField.smul_z, VectorField.neg_z, VectorField.sub_z, VectorField.zero_z,
      Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at this ⊢
    field_simp at this ⊢
    linarith

end MaxwellAF

/-! ### The charge sector: 1865 signs versus the 1873 sign -/

namespace Maxwell1865Full

variable (M : Maxwell1865Full)

/-- (G) in vector form: `e + div D = 0`. -/
theorem eqG_vec : M.e + div M.D = 0 := by
  funext X
  have := M.eqG X
  simp only [Pi.add_apply, Pi.zero_apply, div, MaxwellAF.D] at this ⊢
  linarith

/-- (H) in vector form: `∂e/∂t + div J = 0`. -/
theorem eqH_vec : dt M.e + div M.J = 0 := by
  funext X
  have := M.eqH X
  simp only [Pi.add_apply, Pi.zero_apply, div, MaxwellAF.J] at this ⊢
  linarith

/-- **The 1865 signs freeze the charge.** Equations (A), (C), (G), (H) as printed (with
`C²` magnetic force and displacement, `C¹` conduction current) force the conduction current
to be divergence-free and the free electricity to be constant in time:
`div J = 0` and `∂e/∂t = 0`. -/
theorem charge_frozen (hH : M.Hv.ContDiff 2) (hD : M.D.ContDiff 2) (hJ : M.J.ContDiff 1) :
    div M.J = 0 ∧ dt M.e = 0 := by
  have key := M.div_J_add_dt_div_D hH hD hJ
  have he : M.e = -(div M.D) := eq_neg_of_add_eq_zero_left M.eqG_vec
  have hdte : dt M.e = -(dt (div M.D)) := by rw [he]; exact pd_neg
  have eqH := M.eqH_vec
  constructor <;> funext X <;>
  · have a := congrFun key X
    have b := congrFun eqH X
    have c := congrFun hdte X
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at a b c ⊢
    linarith

end Maxwell1865Full

namespace Maxwell1873

variable (M : Maxwell1873)

/-- (G), 1873 sign, in vector form: `e = div D`. -/
theorem eqG'_vec : M.e = div M.D := by
  funext X
  exact M.eqG' X

/-- **Continuity (H) is a theorem of the corrected system**: from (A), (C) and `e = div D`,
`∂e/∂t + div J = 0` (for `C²` magnetic force and displacement, `C¹` conduction current). -/
theorem continuity (hH : M.Hv.ContDiff 2) (hD : M.D.ContDiff 2) (hJ : M.J.ContDiff 1) :
    dt M.e + div M.J = 0 := by
  rw [M.eqG'_vec, add_comm]
  exact M.div_J_add_dt_div_D hH hD hJ

/-- Equation (H) in Maxwell's component form, derived:
`de/dt + dp/dx + dq/dy + dr/dz = 0`. -/
theorem eqH (hH : M.Hv.ContDiff 2) (hD : M.D.ContDiff 2) (hJ : M.J.ContDiff 1) (X : Spacetime) :
    dt M.e X + dx M.p X + dy M.q X + dz M.r X = 0 := by
  have := congrFun (M.continuity hH hD hJ) X
  simp only [Pi.add_apply, Pi.zero_apply, div, MaxwellAF.J] at this
  linarith

end Maxwell1873

end Maxwell

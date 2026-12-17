import MaxwellLean.ExtendedElectrodynamics

/-!
# No scalar radiation from charge-conserving sources

In extended (gauge-free) electrodynamics the Lorenz scalar `C = div A + (1/c²) ∂φ/∂t` obeys
`□C = μ₀ (∂ρ/∂t + div J)` (`box_C_eq_continuity_anomaly`). Here we upgrade this to a no-go
theorem: for a charge-conserving source `□C = 0`, and the energy method shows that a `C²`
solution of the homogeneous wave equation with bounded spatial support and zero Cauchy data
vanishes. Hence `C ≡ 0` whenever it vanished before the source was switched on.

Main results:
* `dt_waveEnergy`: local energy identity `∂ₜe = (∂ₜC) □C + div((∂ₜC) ∇C)`.
* `hasDerivAt_waveEnergy_integral`: `E(t) = ∫_{ℝ³} e(t, x) dx` is conserved when `□C = 0`.
* `wave_eq_zero_of_zero_data`: uniqueness for `□C = 0`.
* `lorenzScalar_eq_zero`, `lorenzScalar_stays_zero`: the no-go theorem.
* `scalarEnergy_indefinite`: the scalar sector's Noether energy density has indefinite sign.
-/

noncomputable section

namespace Maxwell

open MeasureTheory Filter Topology Set

/-- Spatial points `(x, y, z)`; `Spacetime = ℝ × Space` definitionally. -/
abbrev Space := ℝ × ℝ × ℝ

/-! ### Calculus helpers -/

/-- A field vanishing on an open set has vanishing partial derivatives there. -/
lemma pd_eq_zero_of_eqOn_zero {f : ScalarField} {U : Set Spacetime} (hU : IsOpen U)
    (hf : ∀ p ∈ U, f p = 0) (v : Spacetime) {p : Spacetime} (hp : p ∈ U) : pd v f p = 0 := by
  have h : f =ᶠ[𝓝 p] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hp) hf
  simp [pd, h.fderiv_eq]

/-- The spatial derivative of a time slice is the space-time partial derivative. -/
lemma fderiv_slice {f : ScalarField} (hf : Differentiable ℝ f) (t : ℝ) (x w : Space) :
    fderiv ℝ (fun y : Space => f (t, y)) x w = pd ((0 : ℝ), w) f (t, x) := by
  have h : HasFDerivAt (fun y : Space => ((t, y) : Spacetime))
      (ContinuousLinearMap.inr ℝ ℝ Space) x := hasFDerivAt_prodMk_right t x
  have e : (fun y : Space => f (t, y)) = f ∘ fun y : Space => ((t, y) : Spacetime) := rfl
  rw [e, ((hf (t, x)).hasFDerivAt.comp x h).fderiv]
  rfl

lemma hasDerivAt_slice_time {f : ScalarField} (hf : Differentiable ℝ f) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => f (s, x)) (dt f (t, x)) t := by
  have h : HasDerivAt (fun s : ℝ => ((s, x) : Spacetime)) eT t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hf (t, x)).hasFDerivAt.comp_hasDerivAt t h

/-! ### The energy identity -/

/-- Energy density of a solution of `k ∂²C/∂t² − ∇²C = 0`: `(k (∂C/∂t)² + |∇C|²)/2`. -/
def waveEnergy (k : ℝ) (C : ScalarField) : ScalarField :=
  fun p => (k * dt C p ^ 2 + dx C p ^ 2 + dy C p ^ 2 + dz C p ^ 2) / 2

lemma waveEnergy_eq (k : ℝ) (C : ScalarField) : waveEnergy k C =
    (1 / 2 : ℝ) • (k • (dt C * dt C) + (dx C * dx C + (dy C * dy C + dz C * dz C))) := by
  funext p; simp only [waveEnergy, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring

/-- **Local energy identity** (`C²` fields):
`∂e/∂t = (∂C/∂t) □C + div ((∂C/∂t) ∇C)`. -/
theorem dt_waveEnergy (k : ℝ) {C : ScalarField} (hC : _root_.ContDiff ℝ 2 C) :
    dt (waveEnergy k C) =
      dt C * box k C + (dx (dt C * dx C) + dy (dt C * dy C) + dz (dt C * dz C)) := by
  have d : ∀ v, Differentiable ℝ (pd v C) := differentiable_pd hC
  have dm : ∀ v w, Differentiable ℝ (pd v C * pd w C) := fun v w => (d v).mul (d w)
  rw [waveEnergy_eq]
  simp only [dt, dx, dy, dz]
  rw [pd_const_smul _ (((dm _ _).const_smul k).add ((dm _ _).add ((dm _ _).add (dm _ _)))),
    pd_add ((dm _ _).const_smul k) ((dm _ _).add ((dm _ _).add (dm _ _))),
    pd_add (dm _ _) ((dm _ _).add (dm _ _)), pd_add (dm _ _) (dm _ _),
    pd_const_smul _ (dm _ _), pd_mul (d eT) (d eT), pd_mul (d eX) (d eX), pd_mul (d eY) (d eY),
    pd_mul (d eZ) (d eZ), pd_mul (d eT) (d eX), pd_mul (d eT) (d eY), pd_mul (d eT) (d eZ),
    pd_comm hC eT eX, pd_comm hC eT eY, pd_comm hC eT eZ]
  funext p
  simp only [box, dt, dx, dy, dz, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul]
  ring

/-! ### Integration by parts on `ℝ³` -/

instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _
instance : Measure.IsAddHaarMeasure (volume : Measure Space) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The integral over space of a spatial derivative of a compactly supported `C¹` field
vanishes (no boundary terms). -/
lemma integral_pd_space_eq_zero {g : ScalarField} (hg : _root_.ContDiff ℝ 1 g) {K : Set Space}
    (hK : IsCompact K) (t : ℝ) (hsupp : ∀ x, x ∉ K → g (t, x) = 0) (w : Space) :
    ∫ x : Space, pd ((0 : ℝ), w) g (t, x) = 0 := by
  set G : Space → ℝ := fun y => g (t, y) with hGdef
  have hG : _root_.ContDiff ℝ 1 G := hg.comp (contDiff_const.prodMk contDiff_id)
  have hGc : HasCompactSupport G := HasCompactSupport.intro hK hsupp
  have hcont : Continuous fun x => fderiv ℝ G x w :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : Integrable (fun x => fderiv ℝ G x w) :=
    hcont.integrable_of_hasCompactSupport (hGc.fderiv_apply (𝕜 := ℝ) w)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space => (1 : ℝ)) (g := G) (v := w)
    (by simp) (by simpa using hint)
    (by simpa using hG.continuous.integrable_of_hasCompactSupport hGc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hG.differentiable one_ne_zero) x)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] at key
  simp_rw [← fderiv_slice (diff1 hg)]
  exact key

/-! ### Conservation of energy -/

/-- `C` has bounded spatial support on bounded time intervals: for every `T` there is a compact
`K ⊆ ℝ³` with `C (t, x) = 0` whenever `|t| < T` and `x ∉ K`. (Holds in particular if `C` is
supported in one fixed compact set for all time, and is what finite propagation speed gives
for compactly supported data and sources.) -/
def BoundedSpatialSupport (C : ScalarField) : Prop :=
  ∀ T : ℝ, ∃ K : Set Space, IsCompact K ∧ ∀ t x, |t| < T → x ∉ K → C (t, x) = 0

lemma boundedSpatialSupport_of_fixed {C : ScalarField} {K : Set Space} (hK : IsCompact K)
    (h : ∀ t x, x ∉ K → C (t, x) = 0) : BoundedSpatialSupport C :=
  fun _ => ⟨K, hK, fun t x _ hx => h t x hx⟩

section Energy

variable {k : ℝ} {C : ScalarField}

lemma contDiff_waveEnergy (hC : _root_.ContDiff ℝ 2 C) : _root_.ContDiff ℝ 1 (waveEnergy k C) := by
  have c : ∀ v, _root_.ContDiff ℝ 1 (pd v C) := fun v => contDiff_pd (n := 1) hC v
  rw [waveEnergy_eq]
  exact ((((c eT).mul (c eT)).const_smul k).add (((c eX).mul (c eX)).add
    (((c eY).mul (c eY)).add ((c eZ).mul (c eZ))))).const_smul (1 / 2 : ℝ)

/-- Everything built from `C` vanishes on the open set `{|t| < T, x ∉ K}` outside the support. -/
lemma isOpen_outside {K : Set Space} (hK : IsCompact K) (T : ℝ) :
    IsOpen {p : Spacetime | |p.1| < T ∧ p.2 ∉ K} :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (hK.isClosed.isOpen_compl.preimage continuous_snd)

lemma waveEnergy_eq_zero_outside {K : Set Space} (hK : IsCompact K) {T : ℝ}
    (hsupp : ∀ t x, |t| < T → x ∉ K → C (t, x) = 0) {p : Spacetime}
    (hp : p ∈ {p : Spacetime | |p.1| < T ∧ p.2 ∉ K}) : waveEnergy k C p = 0 := by
  have hz : ∀ v, pd v C p = 0 := fun v =>
    pd_eq_zero_of_eqOn_zero (isOpen_outside hK T) (fun q hq => hsupp q.1 q.2 hq.1 hq.2) v hp
  simp [waveEnergy, hz]

/-- **Energy conservation.** For a `C²` solution of `□C = 0` with bounded spatial support, the
energy `E(t) = ∫_{ℝ³} (k (∂C/∂t)² + |∇C|²)/2` has zero time derivative. -/
theorem hasDerivAt_waveEnergy_integral (hC : _root_.ContDiff ℝ 2 C) (hbox : box k C = 0)
    {K : Set Space} (hK : IsCompact K) {T : ℝ}
    (hsupp : ∀ t x, |t| < T → x ∉ K → C (t, x) = 0) {t₀ : ℝ} (ht₀ : |t₀| < T) :
    HasDerivAt (fun t => ∫ x : Space, waveEnergy k C (t, x)) 0 t₀ := by
  set U : Set Spacetime := {p : Spacetime | |p.1| < T ∧ p.2 ∉ K} with hUdef
  have hU : IsOpen U := isOpen_outside hK T
  have he1 := contDiff_waveEnergy (k := k) hC
  have heU : ∀ p ∈ U, waveEnergy k C p = 0 := fun p hp => waveEnergy_eq_zero_outside hK hsupp hp
  have hdeU : ∀ p ∈ U, dt (waveEnergy k C) p = 0 := fun p hp =>
    pd_eq_zero_of_eqOn_zero hU heU eT hp
  have hde_cont : Continuous (dt (waveEnergy k C)) :=
    (contDiff_pd (n := 0) (by simpa using he1) eT).continuous
  have he_cont : Continuous (waveEnergy k C) := he1.continuous
  have he_diff : Differentiable ℝ (waveEnergy k C) := diff1 he1
  -- a time window around `t₀` inside `(-T, T)`
  set δ : ℝ := (T - |t₀|) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hwin : ∀ s ∈ Metric.closedBall t₀ δ, |s| < T := by
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have := abs_sub_abs_le_abs_sub s t₀
    rw [hδ] at hs; linarith
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ δ).prod hK).exists_bound_of_continuousOn
    hde_cont.continuousOn
  have hslice : ∀ s, |s| < T → ∀ x, x ∉ K → (s, x) ∈ U := fun s hs x hx => ⟨hs, hx⟩
  have hsc : ∀ (h : ScalarField), Continuous h → (∀ p ∈ U, h p = 0) → ∀ s, |s| < T →
      Integrable (fun x : Space => h (s, x)) := fun h hc hz s hs =>
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => hz _ (hslice s hs x hx))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Space))
    (F := fun t x => waveEnergy k C (t, x)) (F' := fun t x => dt (waveEnergy k C) (t, x))
    (x₀ := t₀) (bound := K.indicator fun _ => M) (Metric.ball_mem_nhds t₀ hδpos)
    (Eventually.of_forall fun s =>
      (he_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hsc _ he_cont heU t₀ ht₀)
    (hde_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x s hs => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hM (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩
      · rw [indicator_of_notMem hx,
          hdeU _ (hslice s (hwin s (Metric.ball_subset_closedBall hs)) x hx), norm_zero])
    ((integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet)
    (ae_of_all _ fun x s _ => hasDerivAt_slice_time he_diff s x)
  have hzero : ∫ x : Space, dt (waveEnergy k C) (t₀, x) = 0 := by
    rw [dt_waveEnergy k hC, hbox]
    have c1 : ∀ v, _root_.ContDiff ℝ 1 (pd v C) := fun v => contDiff_pd (n := 1) hC v
    have hg : ∀ v w, _root_.ContDiff ℝ 1 (pd v C * pd w C) := fun v w => (c1 v).mul (c1 w)
    have hgU : ∀ v w, ∀ p ∈ U, (pd v C * pd w C) p = 0 := by
      intro v w p hp
      simp [Pi.mul_apply,
        pd_eq_zero_of_eqOn_zero hU (fun q hq => hsupp q.1 q.2 hq.1 hq.2) v hp]
    have hpdU : ∀ v w u, ∀ p ∈ U, pd u (pd v C * pd w C) p = 0 := fun v w u p hp =>
      pd_eq_zero_of_eqOn_zero hU (hgU v w) u hp
    have hpdc : ∀ v w u, Continuous (pd u (pd v C * pd w C)) := fun v w u =>
      (contDiff_pd (n := 0) (by simpa using hg v w) u).continuous
    have i := fun v w u => hsc _ (hpdc v w u) (hpdU v w u) t₀ ht₀
    have ibp : ∀ v w (u : Space), ∫ x : Space, pd ((0 : ℝ), u) (pd v C * pd w C) (t₀, x) = 0 :=
      fun v w u => integral_pd_space_eq_zero (hg v w) hK t₀
        (fun x hx => hgU v w _ (hslice t₀ ht₀ x hx)) u
    simp only [mul_zero, Pi.zero_apply, zero_add, Pi.add_apply]
    rw [integral_add, integral_add]
    · simp only [dt, dx, dy, dz, eX, eY, eZ]
      rw [ibp, ibp, ibp]
      simp
    · exact i _ _ _
    · exact i _ _ _
    · exact (i _ _ _).add (i _ _ _)
    · exact i _ _ _
  simpa [hzero] using hmain.2

end Energy

/-! ### Uniqueness for the homogeneous wave equation -/

/-- **Uniqueness (energy method).** Let `k > 0`. A `C²` solution of `k ∂²C/∂t² − ∇²C = 0` with
bounded spatial support on bounded time intervals, whose Cauchy data `C(t₀, ·)` and
`∂C/∂t(t₀, ·)` vanish at some time `t₀`, vanishes identically. -/
theorem wave_eq_zero_of_zero_data {k : ℝ} (hk : 0 < k) {C : ScalarField}
    (hC : _root_.ContDiff ℝ 2 C) (hbox : box k C = 0) (hsupp : BoundedSpatialSupport C)
    (t₀ : ℝ) (h0 : ∀ x, C (t₀, x) = 0) (h1 : ∀ x, dt C (t₀, x) = 0) : C = 0 := by
  set E : ℝ → ℝ := fun t => ∫ x : Space, waveEnergy k C (t, x) with hE
  have hderiv : ∀ t, HasDerivAt E 0 t := by
    intro t
    obtain ⟨K, hK, hs⟩ := hsupp (|t| + 1)
    exact hasDerivAt_waveEnergy_integral hC hbox hK hs (by linarith)
  have hconst : ∀ t, E t = E t₀ := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv) t t₀
  have hdiff : Differentiable ℝ C := differentiable_of_contDiff2 hC
  -- the energy vanishes at `t₀`
  have hslice0 : (fun y : Space => C (t₀, y)) = fun _ => 0 := funext h0
  have hsp : ∀ (w : Space) x, pd ((0 : ℝ), w) C (t₀, x) = 0 := by
    intro w x
    rw [← fderiv_slice hdiff, hslice0]
    simp
  have he0 : ∀ x, waveEnergy k C (t₀, x) = 0 := by
    intro x
    simp only [waveEnergy, dt, dx, dy, dz, eX, eY, eZ]
    rw [show pd eT C (t₀, x) = 0 from h1 x, hsp, hsp, hsp]
    ring
  have hE0 : E t₀ = 0 := by simp [hE, he0]
  -- hence the energy density vanishes everywhere
  have he : ∀ t x, waveEnergy k C (t, x) = 0 := by
    intro t x
    obtain ⟨K, hK, hs⟩ := hsupp (|t| + 1)
    have hcont : Continuous fun y : Space => waveEnergy k C (t, y) :=
      (contDiff_waveEnergy (k := k) hC).continuous.comp (continuous_const.prodMk continuous_id)
    have hcs : HasCompactSupport fun y : Space => waveEnergy k C (t, y) :=
      HasCompactSupport.intro hK fun y hy =>
        waveEnergy_eq_zero_outside hK hs (p := (t, y)) ⟨by simp, hy⟩
    have hnn : 0 ≤ fun y : Space => waveEnergy k C (t, y) := fun y => by
      simp only [Pi.zero_apply, waveEnergy]; positivity
    by_contra hne
    have hpos := hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) hcs hnn hne
    have : E t = 0 := (hconst t).trans hE0
    simp only [hE] at this
    linarith
  -- so `∂C/∂t ≡ 0`
  have hdt : ∀ t x, dt C (t, x) = 0 := by
    intro t x
    have h := he t x
    simp only [waveEnergy] at h
    have h2 : k * dt C (t, x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dt C (t, x)), sq_nonneg (dx C (t, x)), sq_nonneg (dy C (t, x)),
        sq_nonneg (dz C (t, x)), mul_nonneg hk.le (sq_nonneg (dt C (t, x)))]
    simpa [hk.ne'] using h2
  funext p
  obtain ⟨t, x⟩ := p
  have hc := is_const_of_deriv_eq_zero (f := fun s => C (s, x))
    (fun s => (hasDerivAt_slice_time hdiff s x).differentiableAt)
    (fun s => by rw [(hasDerivAt_slice_time hdiff s x).deriv, hdt]) t t₀
  simpa [h0 x] using hc

/-! ### The no-go theorem for scalar radiation -/

/-- `C = div A + k ∂φ/∂t` is `C²` for `C³` potentials. -/
lemma contDiff_lorenzScalar (k : ℝ) {A : VectorField} {φ : ScalarField} (hA : A.ContDiff 3)
    (hφ : _root_.ContDiff ℝ 3 φ) : _root_.ContDiff ℝ 2 (div A + k • dt φ) := by
  obtain ⟨hx, hy, hz⟩ := hA
  exact (((contDiff_pd (n := 2) hx eX).add (contDiff_pd (n := 2) hy eY)).add
    (contDiff_pd (n := 2) hz eZ)).add ((contDiff_pd (n := 2) hφ eT).const_smul k)

/-- **No-go theorem for scalar radiation in extended electrodynamics.**

Let `ε₀, μ₀ > 0` and let the `C³` potentials `φ, A` obey the inhomogeneous wave equations
`□φ = ρ/ε₀`, `□A = μ₀ J` (`□ = ε₀μ₀ ∂²/∂t² − ∇²`) with *no* gauge condition. If the source
conserves charge, `∂ρ/∂t + div J = 0`, the scalar field `C = div A + ε₀μ₀ ∂φ/∂t` has bounded
spatial support on bounded time intervals, and `C`, `∂C/∂t` vanish at some instant `t₀`, then
`C ≡ 0` for all time. -/
theorem lorenzScalar_eq_zero {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) {A J : VectorField}
    {φ ρ : ScalarField} (hA : A.ContDiff 3) (hφ : _root_.ContDiff ℝ 3 φ)
    (hρ : Differentiable ℝ ρ) (hJ : J.ContDiff 1)
    (wave_φ : box (ε₀ * μ₀) φ = (1 / ε₀) • ρ) (wave_A : boxV (ε₀ * μ₀) A = μ₀ • J)
    (continuity : dt ρ + div J = 0)
    (hsupp : BoundedSpatialSupport (div A + (ε₀ * μ₀) • dt φ)) (t₀ : ℝ)
    (h0 : ∀ x, (div A + (ε₀ * μ₀) • dt φ) (t₀, x) = 0)
    (h1 : ∀ x, dt (div A + (ε₀ * μ₀) • dt φ) (t₀, x) = 0) :
    div A + (ε₀ * μ₀) • dt φ = 0 :=
  wave_eq_zero_of_zero_data (mul_pos hε hμ) (contDiff_lorenzScalar _ hA hφ)
    (box_C_eq_zero_of_continuity hε.ne' hA hφ hρ hJ wave_φ wave_A continuity) hsupp t₀ h0 h1

/-- **Physical form of the no-go theorem.** If the source conserves charge at all times and the
scalar field `C` vanished identically before some instant `t₀` (e.g. before the source was
switched on), then `C` stays zero forever: a charge-conserving source (an ordinary antenna)
cannot radiate the scalar mode of extended electrodynamics. -/
theorem lorenzScalar_stays_zero {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) {A J : VectorField}
    {φ ρ : ScalarField} (hA : A.ContDiff 3) (hφ : _root_.ContDiff ℝ 3 φ)
    (hρ : Differentiable ℝ ρ) (hJ : J.ContDiff 1)
    (wave_φ : box (ε₀ * μ₀) φ = (1 / ε₀) • ρ) (wave_A : boxV (ε₀ * μ₀) A = μ₀ • J)
    (continuity : dt ρ + div J = 0)
    (hsupp : BoundedSpatialSupport (div A + (ε₀ * μ₀) • dt φ)) (t₀ : ℝ)
    (hpast : ∀ t x, t < t₀ → (div A + (ε₀ * μ₀) • dt φ) (t, x) = 0) :
    div A + (ε₀ * μ₀) • dt φ = 0 := by
  have hU : IsOpen {p : Spacetime | p.1 < t₀} := isOpen_lt continuous_fst continuous_const
  refine lorenzScalar_eq_zero hε hμ hA hφ hρ hJ wave_φ wave_A continuity hsupp (t₀ - 1)
    (fun x => hpast _ x (by linarith)) (fun x => ?_)
  exact pd_eq_zero_of_eqOn_zero hU (fun p hp => hpast p.1 p.2 hp) eT
    (show (t₀ - 1 : ℝ) < t₀ by linarith)

/-! ### Bonus: the scalar mode carries indefinite Noether energy

The extended (gauge-free) theory follows from the Fermi Lagrangian
`−(1/2μ₀) ∂_μA_ν ∂^μA^ν = L_Maxwell − C²/(2μ₀) + (total divergence)`. Pointwise, the scalar
sector `L_C(φ̇) = −(d + k φ̇)²/(2μ₀)` (with `d = div A`, `C = d + k φ̇`) depends on the velocity
`φ̇ = ∂φ/∂t`; its Legendre/Noether energy `h = φ̇ ∂L_C/∂φ̇ − L_C` is
`−C²/(2μ₀) + C·div A/μ₀`, which takes both signs. -/

/-- Scalar-sector Lagrangian density as a function of `φ̇ = ∂φ/∂t`, at fixed `d = div A`. -/
def scalarLagrangian (k μ₀ d : ℝ) (φdot : ℝ) : ℝ := -(d + k * φdot) ^ 2 / (2 * μ₀)

/-- Canonical (Noether) energy density of the scalar sector: `φ̇ ∂L/∂φ̇ − L`. -/
def scalarEnergy (k μ₀ d φdot : ℝ) : ℝ :=
  φdot * deriv (scalarLagrangian k μ₀ d) φdot - scalarLagrangian k μ₀ d φdot

lemma hasDerivAt_scalarLagrangian (k μ₀ d φdot : ℝ) :
    HasDerivAt (scalarLagrangian k μ₀ d) (-(k * (d + k * φdot)) / μ₀) φdot := by
  have h := (((hasDerivAt_id φdot).const_mul k).const_add d).pow 2 |>.neg |>.div_const (2 * μ₀)
  convert h using 1
  · funext x; simp [scalarLagrangian, neg_div]
  · simp only [id]; ring

/-- The scalar-sector energy in terms of `C = div A + k φ̇`: `−C²/(2μ₀) + C div A/μ₀`. -/
theorem scalarEnergy_eq {k μ₀ : ℝ} (hμ : μ₀ ≠ 0) (d φdot : ℝ) :
    scalarEnergy k μ₀ d φdot = -(d + k * φdot) ^ 2 / (2 * μ₀) + (d + k * φdot) * d / μ₀ := by
  rw [scalarEnergy, (hasDerivAt_scalarLagrangian k μ₀ d φdot).deriv, scalarLagrangian]
  field_simp
  ring

/-- **Indefinite sign.** For `μ₀ > 0`, `k ≠ 0` the scalar-sector Noether energy density takes
strictly negative values (a pure time-like mode, `div A = 0`, gives `−C²/(2μ₀) < 0`) as well as
strictly positive ones, so it is neither bounded below nor above by a positive form. -/
theorem scalarEnergy_indefinite {k μ₀ : ℝ} (hk : k ≠ 0) (hμ : 0 < μ₀) :
    scalarEnergy k μ₀ 0 1 < 0 ∧ 0 < scalarEnergy k μ₀ 1 0 := by
  rw [scalarEnergy_eq hμ.ne', scalarEnergy_eq hμ.ne']
  constructor
  · have : 0 < k ^ 2 := by positivity
    have : 0 < 2 * μ₀ := by positivity
    simp only [zero_add, mul_one, mul_zero, zero_div, add_zero]
    rw [neg_div]
    exact neg_neg_of_pos (div_pos (by positivity) this)
  · simp only [mul_zero, add_zero, one_pow, mul_one]
    field_simp
    norm_num

end Maxwell

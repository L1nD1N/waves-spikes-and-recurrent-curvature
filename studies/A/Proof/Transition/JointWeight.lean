module
public import Transition.JointBase

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Wall Filter
open scoped Matrix Real Topology

/-! ## Returning to the original coefficient coordinates

Write η = κ^m and u = ηℓ for the truncated shift ℓ. Splitting the
weight η² equally between the input and the output gives polynomial
changes of coordinates in η and u, including at the origin.
-/

def weightedIn (η u : ℝ) (c : Coeff) : Coeff :=
  ![η*c 0+u*c 1,η*c 1,η^2*c 2,c 3]

def weightedOut (η u : ℝ) (c : Coeff) : Coeff :=
  ![η*c 0-u*c 1,η*c 1,c 2,η^2*c 3]

lemma weightedIn_eq {η : ℝ} (hη : η ≠ 0) (ℓ : ℝ) (c : Coeff) :
    weightedIn η (η*ℓ) c = η • Shear.normalize ℓ η c := by
  ext j
  fin_cases j <;> simp [weightedIn,Shear.normalize,mul_div_cancel₀ _ hη] <;> ring

lemma weightedOut_eq {η : ℝ} (hη : η ≠ 0) (ℓ : ℝ) (c : Coeff) :
    weightedOut η (η*ℓ) c = η • restore ℓ η c := by
  ext j
  fin_cases j <;> simp [weightedOut,restore,mul_div_cancel₀ _ hη] <;> ring

lemma weightedOut_sub (η u : ℝ) (v w : Coeff) :
    weightedOut η u (v-w) = weightedOut η u v - weightedOut η u w := by
  ext j
  fin_cases j <;> simp [weightedOut,mul_sub]
  ring

lemma weighted_apply {A B : Shear.Mat} {η ℓ : ℝ} (hη : η ≠ 0)
    (h : ∀ v, A *ᵥ v = Shear.normalize ℓ η (B *ᵥ restore ℓ η v)) (c : Coeff) :
    weightedOut η (η*ℓ) (A *ᵥ weightedIn η (η*ℓ) c) = η^2 • (B *ᵥ c) := by
  rw [weightedIn_eq hη, Matrix.mulVec_smul, h, restore_normalize _ hη]
  have hr (v : Coeff) : restore ℓ η (η • v) = η • restore ℓ η v := by
    ext j
    fin_cases j <;> simp [restore] <;> ring
  rw [weightedOut_eq hη, hr, restore_normalize _ hη, smul_smul, sq]

variable {m : ℝ} {b : ℝ → Frame}

lemma normalized_outAt (m ℓ : ℝ) {k : ℝ} (hk : 0 < k) (v : Coeff) :
    outAt m 1 *ᵥ v =
      Shear.normalize ℓ (k^m) (columns (kasner m k) *ᵥ restore ℓ (k^m) v) := by
  rw [outAt, mul_one, outgoing, columns_mulVec (shear_form _ _),
    columns_mulVec (kasner_form _ _), normalized_kasner _ _ hk]

theorem error_apply (h : Basis m b) {k : ℝ} (hk : 0 < k) (hs : k ≤ 1) (t : ℝ)
    (c : Coeff) :
    let η := k^m
    let u := η * phaseAt (zin k t)
    error m b k t *ᵥ c =
      weightedOut η u ((scaledAt m b k t - outAt m 1) *ᵥ weightedIn η u c) := by
  have hn := (Real.rpow_pos_of_pos hk m).ne'
  have hi := h.scalar.valid _ (zin_pos hk t)
  have ho := h.scalar.valid _ (zout_pos hk t)
  dsimp only
  rw [error, min_eq_right (Real.rpow_le_one hk.le hs h.pos.le), Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.sub_mulVec, weightedOut_sub, scaledAt,
    weighted_apply hn (scaled_apply m _ _ _ hk hi ho),
    weighted_apply hn (normalized_outAt m _ hk), smul_sub]

variable {κ L : ℕ → ℝ} {l : Filter ℕ}

lemma weightedIn_limit {η u : ℕ → ℝ} {e w : ℝ}
    (hη : Tendsto η l (𝓝 e)) (hu : Tendsto u l (𝓝 w)) (c : Coeff) :
    Tendsto (fun i => weightedIn (η i) (u i) c) l (𝓝 (weightedIn e w c)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact (hη.mul_const _).add (hu.mul_const _)
  · exact hη.mul_const _
  · exact (hη.pow 2).mul_const _
  · exact tendsto_const_nhds

lemma weightedOut_limit {η u : ℕ → ℝ} {e w : ℝ} {v : ℕ → Coeff} {c : Coeff}
    (hη : Tendsto η l (𝓝 e)) (hu : Tendsto u l (𝓝 w)) (hv : Tendsto v l (𝓝 c)) :
    Tendsto (fun i => weightedOut (η i) (u i) (v i)) l (𝓝 (weightedOut e w c)) := by
  have H := tendsto_pi_nhds.mp hv
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact (hη.mul (H 0)).sub (hu.mul (H 1))
  · exact hη.mul (H 1)
  · exact H 2
  · exact (hη.pow 2).mul (H 3)

private lemma mulVec_limit {A : ℕ → Shear.Mat} {M : Shear.Mat}
    {v : ℕ → Coeff} {c : Coeff} (hA : Tendsto A l (𝓝 M)) (hv : Tendsto v l (𝓝 c)) :
    Tendsto (fun i => A i *ᵥ v i) l (𝓝 (M *ᵥ c)) := by
  have hc : Continuous (fun p : Shear.Mat × Coeff => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hc.tendsto _).comp (hA.prodMk_nhds hv)

theorem weight_limit (h : Basis m b) (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1)
    {e w : ℝ} (hη : Tendsto (fun i => κ i ^ m) l (𝓝 e))
    (hu : Tendsto (fun i => κ i ^ m * phaseAt (zin (κ i) (L i))) l (𝓝 w))
    {M : Shear.Mat} (hM : Tendsto (fun i => scaledAt m b (κ i) (L i)) l (𝓝 M))
    (he : ∀ c, weightedOut e w ((M-outAt m 1) *ᵥ weightedIn e w c) = 0) :
    Tendsto (fun i => error m b (κ i) (L i)) l (𝓝 0) := by
  have hc (c : Coeff) : Tendsto (fun i => error m b (κ i) (L i) *ᵥ c) l (𝓝 0) := by
    have H := weightedOut_limit hη hu
      (mulVec_limit (hM.sub_const (outAt m 1)) (weightedIn_limit hη hu c))
    rw [he] at H
    exact H.congr' ((hk.and hs).mono fun i hi => (error_apply h hi.1 hi.2 (L i) c).symm)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa only [basis, Matrix.mulVec_single_one] using! tendsto_pi_nhds.mp (hc (basis j)) i

lemma phase_small (hm : 0 < m) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1) (hz : Tendsto κ l (𝓝 0)) :
    Tendsto (fun i => κ i ^ m * phaseAt (zin (κ i) (L i))) l (𝓝 0) := by
  have hκ : Tendsto κ l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hz,hk⟩
  have hD : ∀ᶠ i in l, 0 ≤ -Real.log (min 1 (zin (κ i) (L i))) ∧
      -Real.log (min 1 (zin (κ i) (L i))) ≤ -Real.log (κ i) := by
    filter_upwards [hk,hs,hL.eventually (eventually_ge_atTop 0)] with i hi h1 ht
    have hh : κ i ≤ min 1 (zin (κ i) (L i)) :=
      le_min h1 (le_mul_of_one_le_right hi.le (Real.one_le_exp ht))
    exact ⟨neg_nonneg.mpr (Real.log_nonpos (hi.le.trans hh) (min_le_left _ _)),
      neg_le_neg (Real.log_le_log hi hh)⟩
  have H := (product_log (tendsto_log_mul_rpow_nhdsGT_zero hm) hκ hD).const_mul wr
  rw [mul_zero] at H
  refine H.congr fun i => ?_
  unfold phaseAt phase
  ring

theorem weight_small (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1) (hz : Tendsto κ l (𝓝 0))
    {M : Shear.Mat} (hM : Tendsto (fun i => scaledAt m b (κ i) (L i)) l (𝓝 M))
    (he : M 2 3 = outAt m 1 2 3) :
    Tendsto (fun i => error m b (κ i) (L i)) l (𝓝 0) := by
  have hη : Tendsto (fun i => κ i ^ m) l (𝓝 0) := by
    simpa only [Real.zero_rpow h.pos.ne'] using hz.rpow_const (p := m) (Or.inr h.pos.le)
  refine weight_limit h hk hs hη (phase_small h.pos hL hk hs hz) hM ?_
  intro c
  ext i
  fin_cases i <;> simp [weightedIn,weightedOut,Matrix.mulVec,dotProduct,
    Fin.sum_univ_four,he]

theorem weight_regular (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1)
    {a : ℝ} (hz : Tendsto κ l (𝓝 a)) (ha : 0 < a)
    (hM : Tendsto (fun i => scaledAt m b (κ i) (L i)) l (𝓝 (outAt m 1))) :
    Tendsto (fun i => error m b (κ i) (L i)) l (𝓝 0) := by
  have hη : Tendsto (fun i => κ i ^ m) l (𝓝 (a^m)) :=
    hz.rpow_const (Or.inl ha.ne')
  have hx : Tendsto (fun i => zin (κ i) (L i)) l atTop :=
    hz.pos_mul_atTop ha (Real.tendsto_exp_atTop.comp hL)
  have hu : Tendsto (fun i => κ i ^ m * phaseAt (zin (κ i) (L i))) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hx.eventually (eventually_ge_atTop 1)] with i hi
    simp [phaseAt, phase, min_eq_left hi]
  refine weight_limit h hk hs hη hu hM ?_
  intro c
  ext i
  fin_cases i <;> simp [weightedOut]

/-! ## The third unweighted column

For the third basis vector the input normalization is exactly η.
This cancels the 1/η in the inverse output change, without the
global η² weight.
-/

theorem third_apply (h : Basis m b) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    scattering m k 0 b t t *ᵥ basis 2 =
      weightedOut (k^m) (k^m * phaseAt (zin k t)) (scaledAt m b k t *ᵥ basis 2) := by
  have hn := (Real.rpow_pos_of_pos hk m).ne'
  have hi := h.scalar.valid _ (zin_pos hk t)
  have ho := h.scalar.valid _ (zout_pos hk t)
  rw [weightedOut_eq hn, scaledAt, scaled_apply m _ _ _ hk hi ho, restore_normalize _ hn,
    ← Matrix.mulVec_smul]
  congr 1
  ext i
  fin_cases i <;> simp [restore,basis,hn]

theorem third_small (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1) (hz : Tendsto κ l (𝓝 0))
    {M : Shear.Mat} (hM : Tendsto (fun i => scaledAt m b (κ i) (L i)) l (𝓝 M)) (he : M 2 2 = 0) :
    Tendsto (fun i => scattering m (κ i) 0 b (L i) (L i) *ᵥ basis 2) l (𝓝 0) := by
  have hη : Tendsto (fun i => κ i ^ m) l (𝓝 0) := by
    simpa only [Real.zero_rpow h.pos.ne'] using hz.rpow_const (p := m) (Or.inr h.pos.le)
  have H := weightedOut_limit hη (phase_small h.pos hL hk hs hz)
    (mulVec_limit hM (tendsto_const_nhds (x := basis 2)))
  have he' : weightedOut 0 0 (M *ᵥ basis 2) = 0 := by
    ext i
    fin_cases i <;> simp [weightedOut,basis,he]
  rw [he'] at H
  exact H.congr' (hk.mono fun i hi => (third_apply h hi (L i)).symm)

theorem third_low (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1) (hz : Tendsto κ l (𝓝 0))
    (hM : Tendsto (fun i => scaledAt m b (κ i) (L i)) l (𝓝 (columns (low m (leading m))))) :
    Tendsto (fun i => scattering m (κ i) 0 b (L i) (L i) *ᵥ basis 2) l (𝓝 0) := by
  apply third_small h hL hk hs hz hM
  simp [columns,low,basis,Pi.single_apply]

theorem kasner_third (m k : ℝ) : columns (kasner m k) *ᵥ basis 2 = basis 2 := by
  rw [columns_mulVec (kasner_form _ _)]
  ext i
  fin_cases i <;> simp [kasner,shear,basis]

/-- At small incoming wavelength parameter, the weighted error
vanishes while the unweighted third-column error tends to −e₃. -/
theorem low_counterexample (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hx : Tendsto (fun i => zin (κ i) (L i)) l (𝓝[>] 0)) :
    Tendsto (fun i => error m b (κ i) (L i)) l (𝓝 0) ∧
    Tendsto (fun i => scattering m (κ i) 0 b (L i) (L i) *ᵥ basis 2) l (𝓝 0) ∧
    Tendsto (fun i => (scattering m (κ i) 0 b (L i) (L i) - columns (kasner m (κ i))) *ᵥ
      basis 2) l (𝓝 (-basis 2)) := by
  obtain ⟨B,hb⟩ := h.near
  have hw := windows_of_le h.pos hk hL hL hx (A := 1) zero_le_one
    (Eventually.of_forall (fun i => by simp))
  have hM : Tendsto (fun i => scaledAt m b (κ i) (L i)) l (𝓝 (columns (low m (leading m)))) := by
    refine (low_x_matrix h.pos (Normalization.leading_positive h.pos).ne' hb hw).congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp hx).1.eventually_lt_const zero_lt_one] with i hi
    rw [scaledAt, phaseAt, min_eq_right hi.le]
  have hz : Tendsto κ l (𝓝 0) := by
    refine squeeze_zero' (hk.mono fun _ hi => hi.le) ?_ (tendsto_nhdsWithin_iff.mp hx).1
    filter_upwards [hk,hL.eventually (eventually_ge_atTop 0)] with i hi ht
    exact le_mul_of_one_le_right hi.le (Real.one_le_exp ht)
  have hs : ∀ᶠ i in l, κ i ≤ 1 := hz.eventually_le_const zero_lt_one
  have ht := third_low h hL hk hs hz hM
  refine ⟨weight_small h hL hk hs hz hM ?_,ht,?_⟩
  · simp [outAt,columns,outgoing,shear,low,basis,Pi.single_apply]
  · simpa only [Matrix.sub_mulVec, kasner_third, zero_sub] using ht.sub_const (basis 2)

theorem unweighted_fails [l.NeBot] (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hx : Tendsto (fun i => zin (κ i) (L i)) l (𝓝[>] 0)) :
    ¬ Tendsto (fun i => scattering m (κ i) 0 b (L i) (L i) - columns (kasner m (κ i)))
      l (𝓝 0) := by
  intro he
  have ht := (low_counterexample h hL hk hx).2.2
  have hu := mulVec_limit he (tendsto_const_nhds (x := basis 2))
  have hbad := congrFun (tendsto_nhds_unique ht hu) 2
  simp [basis] at hbad


/-- Explicit path with L = n and κ = exp(−2n). -/
theorem unweighted_sequence (h : Basis m b) :
    let k := fun n : ℕ => Real.exp (-2 * (n : ℝ))
    Tendsto (fun n : ℕ => error m b (k n) n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => scattering m (k n) 0 b n n *ᵥ basis 2) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ => scattering m (k n) 0 b n n - columns (kasner m (k n)))
      atTop (𝓝 0) := by
  let k := fun n : ℕ => Real.exp (-2 * (n : ℝ))
  have hL : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk : ∀ᶠ i in atTop, 0 < k i := Eventually.of_forall fun _ => Real.exp_pos _
  have hx : Tendsto (fun i : ℕ => zin (k i) i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hk.mono fun i hi => zin_pos hi _⟩
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL).congr
    intro i
    simp only [Function.comp_apply, zin, k, ← Real.exp_add]
    ring_nf
  obtain ⟨hw,ht,_⟩ := low_counterexample h hL hk hx
  exact ⟨hw,ht,unweighted_fails h hL hk hx⟩

end Transition.Joint

module
public import Bianchi32.Interval
public import Bianchi32.Bridge

@[expose] public section
noncomputable section
namespace Bianchi32.Transport
open BianchiZero BianchiPast BianchiAttractor Set Filter
open scoped Topology

/-! Regular arcs of states on a final section. Angular coordinates are real
lifts on the short charts. The first scale is numbered 0, and a center has
the four entries p, q, normalized lambda, normalized h. -/

abbrev Center := Fin 4 → ℝ

def mulW (t : ℝ) (w : W) : W := ⟨t*w.m,t*w.u,t*w.v⟩
def wave (p : ℝ) : W := ray (-2*Real.sin p) (Real.sqrt 3*Real.cos p+Real.sin p)
def line (p q lam h : ℝ) := joint (mulW lam (wave q)) (wave p) (h-lam)

def Good (E : Set ℝ) (c : Center) : Prop :=
  c 1 ∉ E ∧ 0 < c 2 ∧ c 2 < c 3 ∧
  let w := line (c 0) (c 1) (c 2) (c 3)
  0 < w.m ∧ 0 < w.u ∧ 0 < w.v

def RayAt (d : Data) (T p q lam h : ℝ) : Prop :=
  let w := orbit d.val 0
  walls w = mulW T (line p q lam h) ∧ w 3 ≠ 0 ∧
  ∃ r : ℝ, 0 < r ∧ zz w = Real.sqrt 3 * r * Real.cos p ∧
    (if 0 < w 3 then ss w else -ss w) = r * Real.sin p

def LateState (O : Set Data) (N : ℕ) (d : Data) :=
  ∃ x ∈ O, ∃ t : ℝ, N < t ∧ d.val = ratios (orbit x.val t)

/-- A possible endpoint of a finite transported interval. The lower bound
on displacement is measured in the coordinate that stopped first. -/
def Barrier (K : ℕ) (p : ℝ → ℝ) (l r R : ℝ) : Prop :=
  ∃ (j : ℕ) (C : ℝ) (g : ℝ → ℝ), j ≤ K ∧ 0 < C ∧ ContinuousOn g (Icc l r) ∧
    2*C*R ≤ |g r-g l| ∧
    ∀ x ∈ Ioo l r, DifferentiableAt ℝ g x ∧
       ∃ (M : ℝ) (H : Blocks K), 0 ≤ M ∧ |deriv g x| ≤ M * H.a j ∧
         H.a K = |deriv p x| ∧ M * H.J j ≤ C * H.J K

theorem stopped_of_barrier {K : ℕ} {p : ℝ → ℝ} {a b R : ℝ}
    (h : Barrier K p a b R) : Stopped p a b R := by
  obtain ⟨j,C,g,hj,hC,hg,hh,hd⟩ := h
  exact stop_estimate hj hC hg hh hd

structure Arc (O : Set Data) (K : ℕ) (c : Center) (A R : ℝ) where
  l : ℝ
  r : ℝ
  z : ℝ
  T : ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  lam : ℝ → ℝ
  data : Icc l r → Data
  lz : l < z
  zr : z < r
  scale : (K:ℝ) < T
  center : p z = c 0 ∧ q z = c 1 ∧ lam z = c 2
  cp : ContinuousOn p (Icc l r)
  cq : ContinuousOn q (Icc l r)
  cl : ContinuousOn lam (Icc l r)
  cd : Continuous data
  realization : ∀ x : Icc l r, LateState O K (data x) ∧
    RayAt (data x) T (p x) (q x) (lam x) (c 3)
  tangent : ∀ x ∈ Ioo l r, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ q x ∧
    DifferentiableAt ℝ lam x ∧
    ∃ H : Blocks K, (∀ i ≤ K, H.J i ≤ A * 2^i) ∧ 2^K ≤ A * H.J K ∧
      H.a K = deriv p x ∧ |deriv q x| ≤ A * H.b K ∧ |deriv lam x| ≤ A * H.b K
  left : Barrier K p l z R
  right : Barrier K p z r R

variable {K : ℕ} {O : Set Data} {c : Center} {A R : ℝ} (s : Arc O K c A R)

theorem final_speed (x : ℝ) (hx : x ∈ Ioo s.l s.r) :
    DifferentiableAt ℝ s.p x ∧ 0 < deriv s.p x := by
  obtain ⟨hd,_,_,H,_,_,hv,_⟩ := s.tangent x hx
  exact ⟨hd,hv ▸ (cone H K le_rfl).1⟩

theorem view (a : ℝ) (r : ℝ) (hu : |a-c 0| + r ≤ R) :
    ∃ u : Icc (a-r) (a+r) → Icc s.l s.r, Continuous u ∧
      ∀ p : Icc (a-r) (a+r), s.p (u p) = (p:ℝ) := by
  have hc := covers s.lz s.zr s.cp (final_speed s)
    (stopped_of_barrier s.left) (stopped_of_barrier s.right)
  rw [s.center.1] at hc
  have h : Icc (a-r) (a+r) ⊆ s.p '' Icc s.l s.r :=
    (Icc_subset_Icc (by linarith [neg_le_abs (a-c 0)]) (by linarith [le_abs_self (a-c 0)])).trans hc
  have hh : ∀ y : Icc (a-r) (a+r), ∃ x : Icc s.l s.r, s.p x = (y:ℝ) := by
    intro y
    obtain ⟨x,hx,e⟩ := h y.property
    exact ⟨⟨x,hx⟩,e⟩
  choose u hu using hh
  have hm := strictMonoOn_of_deriv_pos (convex_Icc s.l s.r) s.cp (by
    rw [interior_Icc]
    exact fun x hx => (final_speed s x hx).2)
  have he := s.cp.domRestrict.isClosedEmbedding
    (show Function.Injective ((Icc s.l s.r).domRestrict s.p) from
      fun x y hxy => Subtype.ext (hm.injOn x.property y.property hxy))
  refine ⟨u,he.isEmbedding.continuous_iff.mpr ?_,hu⟩
  exact continuous_subtype_val.congr fun y => (hu y).symm

def rate (A : ℝ) (K : ℕ) := 4*A^3*(3/4)^K

theorem drift (H : Blocks K) (hA : 0 < A)
    (h1 : ∀ i ≤ K, H.J i ≤ A * 2^i) (h2 : 2^K ≤ A * H.J K) :
    A * H.b K ≤ rate A K * H.a K := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^K by positivity)
  have hb := H.bnonneg K le_rfl
  calc
    _ ≤ A*H.b K*(A*H.J K) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = A^2*(H.b K * H.J K) := by ring
    _ ≤ A^2*(4*A*H.a K*(3/2)^K) :=
      mul_le_mul_of_nonneg_left (flattening H hA h1) (sq_nonneg _)
    _ = _ := by
      rw [rate, show (3:ℝ)/2 = (3/4)*2 by ring,mul_pow]
      ring

theorem around_center (g : ℝ → ℝ) (hg : ContinuousOn g (Icc s.l s.r))
    (hd : ∀ t ∈ Ioo s.l s.r, DifferentiableAt ℝ g t ∧
        |deriv g t| ≤ rate A K * |deriv s.p t|) (x : ℝ) (hx : x ∈ Icc s.l s.r) :
    |g x - g s.z| ≤ rate A K * |s.p x - s.p s.z| := by
  have hh : ∀ t ∈ Ioo s.l s.r, DifferentiableAt ℝ s.p t ∧ DifferentiableAt ℝ g t ∧
      deriv s.p t ≠ 0 ∧ |deriv g t| ≤ rate A K * |deriv s.p t| :=
    fun t ht => ⟨(final_speed s t ht).1,(hd t ht).1,(final_speed s t ht).2.ne',(hd t ht).2⟩
  rcases lt_trichotomy s.z x with h|h|h
  · have hs := Icc_subset_Icc s.lz.le hx.2
    exact comparison h (s.cp.mono hs) (hg.mono hs)
      (fun t ht => hh t ⟨s.lz.trans ht.1,ht.2.trans_le hx.2⟩)
  · subst x; simp
  · have hs := Icc_subset_Icc hx.1 s.zr.le
    rw [abs_sub_comm (g x),abs_sub_comm (s.p x)]
    exact comparison h (s.cp.mono hs) (hg.mono hs)
      (fun t ht => hh t ⟨hx.1.trans_lt ht.1,ht.2.trans s.zr⟩)

theorem variation (hA : 0 < A) (x : ℝ) (hx : x ∈ Icc s.l s.r) :
    |s.q x - c 1| ≤ rate A K * |s.p x - c 0| ∧
    |s.lam x - c 2| ≤ rate A K * |s.p x - c 0| := by
  rw [←s.center.1,←s.center.2.1,←s.center.2.2]
  refine ⟨around_center s s.q s.cq ?_ x hx,around_center s s.lam s.cl ?_ x hx⟩
  · intro t ht
    obtain ⟨_,hg,_,H,h1,h2,hv,hg',_⟩ := s.tangent t ht
    rw [abs_of_pos (final_speed s t ht).2,←hv]
    exact ⟨hg,hg'.trans (drift H hA h1 h2)⟩
  · intro t ht
    obtain ⟨_,_,hg,H,h1,h2,hv,_,hg'⟩ := s.tangent t ht
    rw [abs_of_pos (final_speed s t ht).2,←hv]
    exact ⟨hg,hg'.trans (drift H hA h1 h2)⟩

/-- All curves have a common angular interval, exact prescribed forward
angle, a constant section height and limits uniform in that angle. -/
def Pencil (O : Set Data) (c : Center) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ T h : ℝ, N < T ∧ |h-c 3| < ε ∧
    ∃ (d : Icc (c 0-r) (c 0+r) → Data) (q lam : Icc (c 0-r) (c 0+r) → ℝ),
      Continuous d ∧ Continuous q ∧ Continuous lam ∧
      ∀ p : Icc (c 0-r) (c 0+r), LateState O N (d p) ∧ RayAt (d p) T p (q p) (lam p) h ∧
        |q p - c 1| < ε ∧ |lam p - c 2| < ε

theorem limit_pencil {c₀ : Center} {seq : ℕ → Center} {k : ℕ → ℕ}
    (hA : 0 < A) (hR : 0 < R) (hk : Tendsto k atTop atTop)
    (hc : Tendsto seq atTop (𝓝 c₀))
    (arcs : ∀ i, Nonempty (Arc O (k i) (seq i) A R)) : Pencil O c₀ (R/2) := by
  intro ε he N
  have hlim : Tendsto (fun j => rate A j * R) atTop (𝓝 0) := by
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)).const_mul (4*A^3)
    simpa [rate] using hu.mul_const R
  have hcoord : ∀ i, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, |seq n i-c₀ i| < δ := by
    intro i δ hδ
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (tendsto_pi_nhds.mp hc i) δ hδ
  obtain ⟨n,hkN,hp,hq,hl,hh,he'⟩ := ((hk.eventually (eventually_ge_atTop N)).and
    ((hcoord 0 (R/2) (by positivity)).and ((hcoord 1 (ε/2) (by positivity)).and
    ((hcoord 2 (ε/2) (by positivity)).and ((hcoord 3 ε he).and
    ((hlim.comp hk).eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)))))))).exists
  obtain ⟨s⟩ := arcs n
  change rate A (k n)*R < ε/2 at he'
  obtain ⟨u,hu,hu'⟩ := view s (c₀ 0) (R/2) (by rw [abs_sub_comm]; linarith)
  refine ⟨s.T,seq n 3,lt_of_le_of_lt (by exact_mod_cast hkN) s.scale,hh,
    s.data ∘ u,fun p => s.q (u p),fun p => s.lam (u p),s.cd.comp hu,
    s.cq.domRestrict.comp hu,s.cl.domRestrict.comp hu,?_⟩
  intro p
  obtain ⟨⟨x,hx,t,ht,hx'⟩,hw⟩ := s.realization (u p)
  rw [hu' p] at hw
  refine ⟨⟨x,hx,t,lt_of_le_of_lt (by exact_mod_cast hkN) ht,hx'⟩,hw,?_⟩
  obtain ⟨h1,h2⟩ := variation s hA (u p) (u p).property
  have hgap : |s.p (u p)-seq n 0| ≤ R := by
    rw [hu' p,abs_le]
    constructor <;> linarith [p.property.1,p.property.2,(abs_lt.mp hp).1,(abs_lt.mp hp).2]
  have hrate : 0 ≤ rate A (k n) := by unfold rate; positivity
  have hh' := (mul_le_mul_of_nonneg_left hgap hrate).trans_lt he'
  exact ⟨lt_of_le_of_lt (abs_sub_le _ (seq n 1) _)
      (by linarith only [h1,hq,hh']),
    lt_of_le_of_lt (abs_sub_le _ (seq n 2) _) (by linarith only [h2,hl,hh'])⟩

end Bianchi32.Transport

module
public import Bianchi32.PathLimit
public import Bianchi32.TrueCurve

@[expose] public section
noncomputable section
namespace Bianchi32.Flight
open BianchiZero BianchiPast BianchiAttractor Filter Chamber Set Transport
open scoped Topology

/-- The angular reparametrization is fixed before the pencil scale is chosen.
This allows the same observation time formula throughout the angular interval. -/
structure Family (O : Set Data) (u : Center) (l r : ℝ) (N : ℕ) (p : Icc l r → ℝ) where
  T : ℕ → ℝ
  d : ℕ → Icc l r → Data
  grow : Tendsto T atTop atTop
  cd : ∀ n, Continuous (d n)
  late : ∀ n x, LateState O N (d n x)
  converge : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (x : ℕ → Icc l r) (y : Icc l r),
    Tendsto x atTop (𝓝 y) →
    AtRay (fun n => d (k n) (x n)) (T ∘ k) (line (p y) (u 1) (u 2) (u 3)) (wave (p y))

theorem family_of_pencil {O : Set Data} {u : Center} {w l r : ℝ}
    (beam : Pencil O u w) {p : Icc l r → ℝ} (cp : Continuous p)
    (hi : ∀ x, p x ∈ Icc (u 0-w) (u 0+w) ∧ Inside (line (p x) (u 1) (u 2) (u 3)))
    (N : ℕ) : Nonempty (Family O u l r N p) := by
  obtain ⟨e,he,he'⟩ := small_tolerances
  choose T h hT hh d q a cd _ _ H using fun n => beam (e n) (he n) (N+n)
  let f : Icc l r → Icc (u 0-w) (u 0+w) := fun x => ⟨p x,(hi x).1⟩
  have cf : Continuous f := cp.subtype_mk _
  have g : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    exact (show (n:ℝ) ≤ ((N+n:ℕ):ℝ) by simp).trans (hT n).le
  refine ⟨T,fun n => d n ∘ f,g,fun n => (cd n).comp cf,?_,?_⟩
  · intro n x
    obtain ⟨d₀,hd₀,t,ht,h₀⟩ := (H n (f x)).1
    exact ⟨d₀,hd₀,t,lt_of_le_of_lt (by simp) ht,h₀⟩
  · intro k hk x y hx
    apply ray_limit (p := p ∘ x) (q := fun n => q (k n) (f (x n)))
      (a := fun n => a (k n) (f (x n))) (h := h ∘ k) (g.comp hk) ((cp.tendsto y).comp hx)
    · exact limit_near (he'.comp hk) fun n => (H (k n) (f (x n))).2.2.1
    · exact limit_near (he'.comp hk) fun n => (H (k n) (f (x n))).2.2.2
    · exact (limit_near he' hh).comp hk
    · exact fun n => (H (k n) (f (x n))).2.1
    · exact (hi y).2

def elapsed (u : Center) (Q C δ x : ℝ) :=
  height (mulW C (Aim.pos Q x δ)) - u 3

theorem interpolate {O : Set Data} {u : Center} {Q C l r δ ε : ℝ}
    {N : ℕ} {p : Icc l r → ℝ} (hl : 0 < l) (hr : r < 1)
    (hC : 0 < C) (hε : 0 < ε) (F : Family O u l r N p)
    (hg : ∀ x : Icc l r, Inside (line (p x) (u 1) (u 2) (u 3)) ∧
      Inside (mulW C (Aim.pos Q x δ)) ∧
      GoodPath (line (p x) (u 1) (u 2) (u 3)) (wave (p x))
        (mulW C (Aim.pos Q x δ)) (unitDir (hp x 0))) :
    ∀ᶠ n in atTop, ∀ x : Icc l r,
      Aim.tracks (advance (F.d n x) (elapsed u Q C δ x * F.T n)) Q x δ (C*F.T n) ε := by
  apply uniform_interval
  intro k hk x y hx
  obtain ⟨hi,hz,g⟩ := hg y
  have hv := F.converge k hk x y hx
  obtain ⟨L,sc⟩ := scale_available (F.grow.comp hk)
  let t (n : ℕ) := elapsed u Q C δ (x n) * F.T (k n)
  have hc : Continuous (fun z : Icc l r => elapsed u Q C δ z) :=
    (flight_cont hl hr).sub continuous_const
  have ht : Tendsto (fun n => t n / (F.T ∘ k) n) atTop
      (𝓝 (height (mulW C (Aim.pos Q y δ)) - height (line (p y) (u 1) (u 2) (u 3)))) := by
    rw [line_height]
    refine ((hc.tendsto y).comp hx).congr' ?_
    filter_upwards [sc.top.eventually (eventually_gt_atTop 0)] with n hn
    exact (mul_div_cancel_right₀ _ hn.ne').symm
  exact eventual_tracking hl hr hC hε hx
    (propagate enter finish pass sc g hz hv (clear_of_inside sc hv hi) ht)

theorem approximable {O : Set Data} {u : Center} {w Q : ℝ} (beam : Pencil O u w)
    (hQ : Q < -2) (haim : Aimed u w Q) : Aim.Approximable O Q := by
  obtain ⟨C,hC,p,a,b,ha,hb,hp,hw,δ₀,hδ₀,hg⟩ := haim
  obtain ⟨a',b',ha',hb',ha₁,hb₁,h₀,h₁⟩ := shrink ha hb hQ
  refine ⟨a',b',ha₁,hb₁,?_⟩
  intro l hl r hr
  have hl' : 0 < l := h₀.trans hl.1
  have hr' : r < 1 := hr.2.trans h₁
  have hI : Icc l r ⊆ Icc a b :=
    Icc_subset_Icc (ha'.trans hl.1.le) (hr.2.le.trans hb')
  let P (x : Icc l r) := p (x:ℝ)
  have hc : Continuous P := (hp.mono hI).domRestrict
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ ε hε N K
  obtain ⟨F⟩ := family_of_pencil beam hc (fun x => hw _ (hI x.property)) N
  have H := interpolate (Q := Q) (δ := δ) hl' hr' hC hε F
    (fun x => ⟨(hw _ (hI x.property)).2,hg δ hδ _ (hI x.property)⟩)
  obtain ⟨n,hf,ht,hk⟩ := (H.and ((F.grow.eventually (eventually_gt_atTop 0)).and
    ((F.grow.const_mul_atTop hC).eventually (eventually_gt_atTop K)))).exists
  let t (x : Icc l r) := elapsed u Q C δ x * F.T n
  have hct : Continuous t :=
    ((flight_cont hl' hr').sub continuous_const).mul continuous_const
  refine ⟨C*F.T n,mul_pos hC ht,hk,fun x => advance (F.d n x) (t x),
    ?_,fun x => ⟨advance_late (F.late n x) ?_,hf x⟩⟩
  · simpa only [Function.comp_def] using advance_cont.comp ((F.cd n).prodMk hct)
  · have hh := gain (hg δ hδ _ (hI x.property)).2
    rw [line_height] at hh
    exact (mul_pos (sub_pos.mpr hh) ht).le

end Bianchi32.Flight

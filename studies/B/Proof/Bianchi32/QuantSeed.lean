module
public import Bianchi32.QuantTrace

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


/-! Uniform initiation inside an arbitrary open set. The angular rate
is normalized once, by that parameter's initial support. -/

variable {O : Set Data} {W : Occ.Window O} {l : Ladder W} {p : Plan}
  {K i : ℕ} {d : Data} {c : Center} {r t s ε x : ℝ} {D : ℝ → ℝ} {f : ℝ → Data}

def Rates (l : Ladder W) (D : ℝ → ℝ) (r : ℝ) :=
  ∀ x ∈ Icc (-r) r, D x ≤ 1 ∧ 1 ≤ 2000*l.t 0*D x

theorem seed (h : Trace l K c) (P : Central.Pencil O (mark h 0) (h.time 0) 1 ε)
    (hr : r < ε) :
    Ribbon h (baseRate P.f) 0 P.f r ∧ Rates l (baseRate P.f) r := by
  let p := l.atIndex K 0
  have hs : Site p (mark h 0) := at_mark h (Nat.zero_le K)
  have he (x : ℝ) (hx : x ∈ Icc (-r) r) : |x| < ε := (abs_le.mpr hx).trans_lt hr
  have hc (x : ℝ) (hx : x ∈ Icc (-r) r) : Aligned (mark h 0) (P.f x) (p.layer/2) :=
    fun j => (P.close x (he x hx).le j).le.trans
      (by linarith only [p.layer_wide,p.w0])
  refine ⟨⟨P.base,?_,?_⟩,?_⟩
  · intro x hx
    have hh := he x hx
    have hf := P.smoothAt hh.le
    have hn : ∀ᶠ y in 𝓝 x, |y| < ε := continuous_abs.continuousAt.eventually (gt_mem_nhds hh)
    have h₀ := hc x hx
    have ha := hs.clear h₀
    obtain ⟨hb,hp,ht⟩ := section_initial (p₀ := P.p) (q₀ := P.q) (l₀ := P.lam)
      (h := P.h) hf zero_lt_one (hn.mono fun y hy => P.ray y hy.le) ha
    refine ⟨⟨hf,?_,ht,initial_control hs h₀ hp hb⟩,h₀⟩
    filter_upwards [hn] with y hy
    have hzero := P.level 0 (by rw [abs_zero]; exact (abs_nonneg x).trans hh.le)
    exact ((P.level _ hy.le).trans hzero.symm).trans
      (congrArg (fun d : Data => height (walls (orbit d.val 0))) P.base)
  · intro x hx
    obtain ⟨a,ha,hh⟩ := P.reach _ (he x hx).le
    exact ⟨a,ha,h.time 0,half_le_self ((l.tp 0).le.trans
      (h.range 0 (Nat.zero_le K)).1),hh⟩
  · exact fun x hx => (initial_rate hs (hc x hx) (P.jet_a (he x hx))).2

theorem start_ribbon (ho : IsOpen O) (l : Ladder W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {K : ℕ} {c : Center} (h : Trace l K c) (r : ℝ), r < ε →
    ∃ (D : ℝ → ℝ) (f : ℝ → Data), Ribbon h D 0 f r ∧ Rates l D r := by
  obtain ⟨ε,hε,H⟩ := Central.uniform_pencil ho W.compact W.sub
    (by norm_num : (0:ℝ) < 1) (8*l.t 0) (l.t 0) (11/10*l.t 0)
  refine ⟨ε,hε,?_⟩
  intro K c h r hr
  have hn := Nat.zero_le K
  have hs := at_mark h hn
  have hh : Free.Above 10 (walls (orbit h.d.val (h.time 0))) := by
    have ht := hs.high
    rw [mark,run_advance,add_zero] at ht
    exact fun i => le_trans (by linarith only [(l.atIndex K 0).layer_wide,
      (l.atIndex K 0).w0]) (ht i)
  have hu : ∀ i, coord i (walls (orbit h.d.val (h.time 0))) ≤ 8*l.t 0 := by
    have ht := hs.log
    rw [mark,run_advance,add_zero] at ht
    exact fun i => (le_abs_self _).trans (ht i)
  obtain ⟨P⟩ := H h.d (h.time 0) h.seed (h.range _ hn) hh hu
  exact ⟨_,_,seed h P hr⟩

end Bianchi32.Quant


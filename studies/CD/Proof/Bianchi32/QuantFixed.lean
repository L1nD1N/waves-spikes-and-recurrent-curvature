module
public import Bianchi32.QuantDirect

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Central.Final

/-! No limiting interchange is necessary. A single choice of δ works
for every finite horizon. Only the initial interval shrinks with T.
The terminal interval has a strictly positive uniform angular width. -/

variable {O : Set Data} {W : Occ.Window O} {l : Ladder W}
  {K : ℕ} {c : Center} {r ρ ε δ : ℝ} {D : ℝ → ℝ} {f : ℝ → Data}
  {C : Set Center} {h : Trace l K c}

theorem fix_width (l : Ladder W) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ l.X^10000*δ ≤ 1 ∧ l.X^10000*δ ≤ ρ := by
  have hx := pow_pos l.xp 10000
  let δ := min (ε/2) (min (1/l.X^10000) (ρ/l.X^10000))
  have hs : δ ≤ ε/2 := min_le_left _ _
  have hb : δ ≤ min (1/l.X^10000) (ρ/l.X^10000) := min_le_right _ _
  refine ⟨δ,by unfold δ; positivity,by linarith only [hs,hε],?_,?_⟩
  · rw [mul_comm]; exact (le_div_iff₀ hx).mp (hb.trans (min_le_left _ _))
  · rw [mul_comm]; exact (le_div_iff₀ hx).mp (hb.trans (min_le_right _ _))

theorem terminal_family (l : Ladder W) (ho : IsOpen O) (ht : ChartReady C ρ) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : ℕ} {c : Center} (h : Trace l K c), c ∈ C →
      ∃ (r : ℝ) (D : ℝ → ℝ) (f : ℝ → Data),
        0 < r ∧ l.t K*r = δ ∧ Rates l D r ∧ Ribbon h D K f r ∧
        Nonempty (Chart c (l.t K) ρ f (Icc (-r) r) 0) := by
  obtain ⟨ε,hε,H⟩ := start_ribbon ho l
  obtain ⟨δ,hδ,he,h₁,h₂⟩ := fix_width l hε hρ
  refine ⟨δ,hδ,?_⟩
  intro K c h hc
  let r := δ/l.t K
  have hr : 0 < r := div_pos hδ (l.tp K)
  have he' : l.t K*r = δ := mul_div_cancel₀ _ (l.tp K).ne'
  obtain ⟨D,f,hf,hd⟩ := H h r ((div_le_self hδ.le (l.t1 K)).trans_lt he)
  rw [←he'] at h₁ h₂
  obtain ⟨g,hg⟩ := run_series h hr h₁ (fun x hx => (hd x hx).1) hf le_rfl
  exact ⟨r,D,g,hr,he',hd,hg,hg.chart hc ht hr hd h₂⟩

end Bianchi32.Quant


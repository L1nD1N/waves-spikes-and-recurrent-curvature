module
public import Bianchi32.QuantNode

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


/-! Change of scale at the common horizontal section. Both the actual
center and the derivative ratio D are retained across all blocks. -/

variable {O : Set Data} {W : Occ.Window O} {l : Ladder W} {p q : Plan}
  {K i : ℕ} {d : Data} {c : Center} {r t δ : ℝ} {D : ℝ → ℝ} {f : ℝ → Data}

theorem one_block (h : Free.Sample p.scale d t) (hs : Site p d)
    (ht : q.T = 2*p.T) (hw : p.scale.A ≤ q.layer)
    (hb : Funded p i) (hr : 0 < r)
    (hc : widthCost p 1*r ≤ 1/p.x^22) (hd : ∀ x ∈ Icc (-r) r, D x ≤ 1)
    (h0 : f 0 = d) (hf : ∀ x ∈ Icc (-r) r, Node p i (D x) d f x) :
    ∃ g : ℝ → Data, g 0 = advance d t ∧
      ∀ x ∈ Icc (-r) r, Node q (i+1) (D x) (advance d t) g x ∧ Follows (f x) (g x) t := by
  obtain ⟨k,hk,h'⟩ := p.ready h
  have hn : (↑(0:ℕ):ℝ)+2*((k:ℝ)+1) ≤ p.x^8 := by
    rw [Nat.cast_zero,zero_add]
    exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le p.x1 p.x2 (by decide))
  obtain ⟨g,hg,H⟩ := follow_chain hk hb (in_range hs.bounded h.upper) hn hr hd hc h0
    (fun x hx => hs.beam (hf x hx))
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := H x hx
  rw [←ht] at h₁
  exact ⟨⟨h₁,fun j => (h₂ j).trans (by linarith only [hw,p.scale.margin_pos])⟩,h₃⟩

namespace Ladder
variable (l)

theorem tp (i : ℕ) : 0 < l.t i := (l.atIndex 0 i).T0
theorem t1 (i : ℕ) : 1 ≤ l.t i := (l.atIndex 0 i).T1

theorem layer_link (K i : ℕ) :
    (l.atIndex K i).scale.A ≤ (l.atIndex K (i+1)).layer := by
  have h : 1/2 ≤ 1/l.c := one_div_le_one_div_of_le l.cp
    ((single l.factor.le (by decide : 1 ≤ 10000)).trans_eq l.power)
  have hc : 1/l.c ≤ 1 := (div_le_one l.cp).mpr l.factor.le
  have he := Occ.taper_adjacent (one_div_pos.mpr l.xp).le h hc K i
  rw [l.taper,l.taper] at he
  have hh := Occ.taper_link (l.tp i) (l.atIndex K i).a1 (l.atIndex K i).a2 he
  rw [←l.twice i] at hh
  exact hh

theorem width (h : i ≤ K) (hr : 0 ≤ r) (hd : l.X^10000 * (l.t K*r) ≤ δ) :
    (l.atIndex K i).x^22 * (widthCost (l.atIndex K i) 1 * r) ≤ δ := by
  let p := l.atIndex K i
  have hh : p.x^74 * p.T ≤ l.X^10000*l.t K :=
    (mul_le_mul_of_nonneg_right (Quant.power p.x1 (by decide : 74 ≤ 10000)) p.T0.le).trans (l.right K i h)
  change p.x^22 * (p.x^52*1*p.T*r) ≤ δ
  linarith only [mul_le_mul_of_nonneg_right hh hr,hd]

theorem fits (h : i ≤ K) (hr : 0 ≤ r) (hd : l.X^10000 * (l.t K*r) ≤ 1) :
    widthCost (l.atIndex K i) 1*r ≤ 1/(l.atIndex K i).x^22 := by
  rw [le_div_iff₀ (pow_pos (l.atIndex K i).x0 _),mul_comm]
  exact l.width h hr hd

end Ladder

abbrev Trace (l : Ladder W) (K : ℕ) (c : Center) :=
  Occ.Track W l.t (fun i => 1/(l.atIndex K i).x) (fun i => (l.atIndex K i).scale) K c

def mark (h : Trace l K c) (i : ℕ) := advance h.d (h.time i)

theorem at_mark (h : Trace l K c) (hi : i ≤ K) : Site (l.atIndex K i) (mark h i) := by
  constructor
  · rw [mark,run_advance,add_zero]; exact h.interior i hi
  · rw [mark,run_advance,add_zero]; exact h.upper i hi

def From (O : Set Data) (s : ℝ) (d : Data) :=
  ∃ x ∈ O, ∃ t, s/2 ≤ t ∧ d = advance x t

theorem From.extend {e : Data} {s : ℝ} (h : From O s d) (he : Follows d e (t-s)) :
    From O t e := by
  obtain ⟨x,hx,u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := he
  exact ⟨x,hx,u+v,by linarith only [hu,hv],advance_add _ _ _⟩

theorem From.late {N : ℕ} (h : From O t d) (ht : (N:ℝ) < t/2) : LateState O N d := by
  obtain ⟨x,hx,u,hu,rfl⟩ := h
  exact ⟨x,hx,u,ht.trans_le hu,rfl⟩

end Bianchi32.Quant


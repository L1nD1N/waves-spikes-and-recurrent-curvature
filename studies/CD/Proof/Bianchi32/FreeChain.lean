module
public import Bianchi32.FreeIdentify

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! Existence of an exact finite decomposition. The only one-wall input is
a bound for a single passage at a tested entry. No list of ideal hits,
regularity of intermediate nominal lines, or a bound on the number of
actual contacts is assumed. -/

variable {p : Scale} {e d : Data} {s t u h : ℝ} {i j : Wall} {k : ℕ}
    {P : Wall → Data → ℝ → Prop}

theorem Tested.shift (ht : Tested p d t) (hs : 0 ≤ s) :
    Tested p (advance d s) (t-s) := by
  intro v hv
  rw [run_advance]
  exact ht _ ⟨add_nonneg hs hv.1,by linarith [hv.2]⟩

theorem Exit.ready (he : Exit p d i s) (hi : Entry p d i) : Ready p (advance d s) := by
  have far (j : Wall) (hj : j ≠ i) : p.A/2 ≤ coord j (walls (orbit d.val s)) := by
    have hu := (abs_le.mp (wall_change d j s)).1
    rw [abs_of_nonneg he.duration.1] at hu
    linarith only [hi.far j hj,hu,he.duration.2,p.margin,p.cut,p.duration]
  constructor
  · intro j
    rw [run_advance,add_zero]
    by_cases hj : j = i
    · exact hj.symm ▸ he.clear
    · linarith only [far j hj,p.margin,p.duration,p.cut]
  · intro j
    rw [run_advance,add_zero]
    intro h
    by_cases hj : j = i
    · exact hj.symm ▸ he.outgoing
    · exact (h.not_ge (far j hj)).elim

theorem Exit.remaining (he : Exit p d i s) (hi : Entry p d i)
    (ht : 0 ≤ t) (hf : Above p.A (walls (orbit d.val t))) : p.A ≤ 48*(t-s) := by
  have hh := (abs_le.mp (wall_change d i t)).2
  rw [abs_of_nonneg ht] at hh
  linarith only [hh,hi.cut,hf i,he.duration.2,p.margin,p.duration,p.cut]

theorem Exit.distinct (he : Exit p d i s) (hg : Gap p (advance d s) (.incoming j) (-p.L) t) :
    i ≠ j := by
  intro h
  subst j
  have hu := hg.window.transverse
  simp only [Face.slope,Face.normal,run_advance,add_zero] at hu
  linarith only [hu,he.outgoing]

theorem Chain.duration_bound (hc : Chain p h P d t k) :
    ((k:ℝ)+1)*p.A ≤ 48*t := by
  induction hc with
  | finish last => simpa using last.length
  | bounce gap _ leave _ _ ih =>
    push_cast
    linarith only [ih,gap.length,leave.duration.1]

theorem Chain.count (hc : Chain p h P d t k) (ht : t ≤ p.H) :
    ((k:ℝ)+1)*p.A ≤ 48*p.H := hc.duration_bound.trans (by linarith)

theorem Chain.endpoint (hc : Chain p h P d t k) :
    height (walls (orbit d.val t)) = h := by
  induction hc with
  | finish last => exact last.hit
  | bounce _ _ _ _ _ ih => simpa only [run_advance,add_assoc] using ih

theorem chain_steps (pass : Passages p P) (n : ℕ)
    (hn : 48*t < (n:ℝ)*p.A) (ht : p.A ≤ 48*t) (hh : t ≤ p.H)
    (hd : Ready p d) (he : Above p.A (walls (orbit d.val t))) (hk : Tested p d t) :
    ∃ k, Chain p (height (walls (orbit d.val t))) P d t k := by
  induction n generalizing d t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    linarith [p.margin_pos]
  | succ n ih =>
    rcases (hd.alternative (t := t)) with hf|⟨s,hs,hf,i,hi⟩
    · exact ⟨0,.finish (final_gap ht hh hf he)⟩
    obtain ⟨gap,en⟩ := incoming_gap hd ⟨hs.1,hs.2.trans hh⟩ hf hi
      (hk s ⟨hs.1.le,hs.2⟩ (hf s ⟨hs.1.le,le_rfl⟩) i hi)
    obtain ⟨u,ex,pp⟩ := pass i (advance d s) en
    have he' : Above p.A (walls (orbit (advance d s).val (t-s))) := by
      rwa [run_advance,add_sub_cancel]
    have hl := ex.remaining en (sub_nonneg.mpr hs.2) he'
    have hpos := ex.duration.1
    have hn' : 48*(t-s-u) < (n:ℝ)*p.A := by
      push_cast at hn
      linarith only [hn,gap.length,hpos]
    have he'' : Above p.A (walls (orbit (advance (advance d s) u).val (t-s-u))) := by
      rwa [run_advance,add_sub_cancel]
    obtain ⟨k,tail⟩ := ih hn' hl (by linarith [hs.1]) (ex.ready en) he''
      ((hk.shift hs.1.le).shift hpos)
    rw [run_advance,add_sub_cancel,run_advance,add_sub_cancel] at tail
    have H := Chain.bounce gap en ex pp tail
    rw [show s+u+(t-s-u) = t by ring] at H
    exact ⟨k+1,H⟩

theorem Sample.chain (hs : Sample p d t) (pass : Passages p P) :
    ∃ k, Chain p (height (walls (orbit d.val t))) P d t k ∧ ((k:ℝ)+1)*p.A ≤ 48*p.H := by
  obtain ⟨n,hn⟩ := exists_nat_gt (48*t/p.A)
  obtain ⟨k,hk⟩ := chain_steps pass n ((div_lt_iff₀ p.margin_pos).mp hn)
    hs.length hs.upper (Ready.initial hs.start) hs.stop hs.tested
  exact ⟨k,hk,hk.count hs.upper⟩

end Bianchi32.Free

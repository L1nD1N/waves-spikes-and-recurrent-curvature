module
public import Bianchi32.CentralTube

@[expose] public section
noncomputable section
namespace Bianchi32.Central
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport
open scoped Real Topology

open Occ Flight

/-! Initial curves in a horizontal section. The positive radius is
uniform over the source compact set and the closed time interval. -/

structure Pencil (O : Set Data) (d : Data) (s δ ε : ℝ) where
  f : ℝ → Data
  p : ℝ
  q : ℝ
  lam : ℝ
  h : ℝ
  base : f 0 = d
  pos : 0 < lam
  lt : lam < h
  smooth : ∀ y : ℝ, |y| ≤ ε → ContDiffAt ℝ ⊤ (fun z => (f z).val) y
  reach : ∀ y : ℝ, |y| ≤ ε → ∃ x ∈ O, f y = advance x s
  ray : ∀ y : ℝ, |y| ≤ ε → RayAt (f y) 1 (p+y) q lam h
  clear : ∀ y : ℝ, |y| ≤ ε → Free.Above 9 (walls (orbit (f y).val 0))
  close : ∀ y : ℝ, |y| ≤ ε → ∀ i, |coord i (walls (orbit (f y).val 0)) -
      coord i (walls (orbit d.val 0))| < δ

variable {O : Set Data} {D : Set Vec} {B T U s δ ε : ℝ} {d : Data}

namespace Pencil

variable (P : Pencil O d s δ ε)

theorem late {N : ℕ} (ht : N < s) {y : ℝ} (hy : |y| ≤ ε) : LateState O N (P.f y) := by
  obtain ⟨x,hx,he⟩ := P.reach y hy
  exact ⟨x,hx,s,ht,congrArg Subtype.val he⟩

theorem unit (y : ℝ) (hy : |y| ≤ ε) : Free.unitVel (orbit (P.f y).val 0) = wave (P.p+y) :=
  unitVel_wave (P.clear _ hy) (P.ray _ hy)

theorem logs (y : ℝ) (hy : |y| ≤ ε) :
    walls (orbit (P.f y).val 0) = Transport.line (P.p+y) P.q P.lam P.h := by
  simpa only [mulW,one_mul] using (P.ray _ hy).1

theorem level (y : ℝ) (hy : |y| ≤ ε) : height (walls (orbit (P.f y).val 0)) = P.h := by
  rw [P.logs y hy]
  have he (a b : W) (l t : ℝ) :
      height (joint (mulW l a) b t) = l * height a + t * height b := by
    simp only [height,joint,mulW]
    ring
  rw [Transport.line,he,wave_height,wave_height]
  ring

end Pencil

theorem normalized (hl : Free.Above 10 (walls (orbit d.val 0)))
    (hu : ∀ i : Wall, coord i (walls (orbit d.val 0)) ≤ B) :
    LogVol.signedScaled 1 d.val ∈ normalizedBox 10 B := by
  rw [orbit_zero] at hl hu
  have hp : |if 0 < yy (stateOf d.val) then LogVol.angle (stateOf d.val)
        else -LogVol.angle (stateOf d.val)| ≤ π := by
    split <;> simpa using angle_bound (stateOf d.val)
  simp only [LogVol.signedScaled,div_one]
  constructor
  · intro i
    fin_cases i
    · exact hl .frame1
    · exact hl .frame3
    · exact hl .curvature
    · exact (abs_le.mp hp).1
  · intro i
    fin_cases i
    · exact hu .frame1
    · exact hu .frame3
    · exact hu .curvature
    · exact (abs_le.mp hp).2

theorem of_back {e : Data} (hb : flow (-s) e.val ∈ Subtype.val '' O) :
    ∃ x ∈ O, e = advance x s := by
  obtain ⟨x,hx,he⟩ := hb
  refine ⟨x,hx,Subtype.ext ?_⟩
  change e.val = flow s x.val
  rw [he,←flow_add,neg_add_cancel,flow_zero]

private theorem shifted {x z : Vec} (b : Bool) (hx : x ∈ normalizedBox 10 B)
    (hz : dist z x < min 1 δ) :
    (9 ≤ z 0 ∧ 9 ≤ z 1 ∧ 9 ≤ z 2) ∧
      (∀ i, |coord i (walls (orbit (decode b z).val 0)) -
        coord i (walls (orbit (decode b x).val 0))| < δ) := by
  have hc (i) : |z i - x i| < min 1 δ := by
    rw [←Real.dist_eq]
    exact (dist_le_pi_dist z x i).trans_lt hz
  have h₀ : 10 ≤ x 0 := hx.1 0
  have h₁ : 10 ≤ x 1 := hx.1 1
  have h₂ : 10 ≤ x 2 := hx.1 2
  have h (i) : -(1:ℝ) < z i - x i := (abs_lt.mp (lt_min_iff.mp (hc i)).1).1
  have hm : 9 ≤ z 0 := by linarith [h 0]
  have hu : 9 ≤ z 1 := by linarith [h 1]
  have hv : 9 ≤ z 2 := by linarith [h 2]
  refine ⟨⟨hm,hu,hv⟩,?_⟩
  rw [decode_walls b (x := z) (by linarith) (by linarith) (by linarith),
    decode_walls b (x := x) (by linarith) (by linarith) (by linarith)]
  intro i
  cases i
  · exact (lt_min_iff.mp (hc 0)).2
  · exact (lt_min_iff.mp (hc 1)).2
  · exact (lt_min_iff.mp (hc 2)).2

private theorem pencil_of_shift {c : Center} (b : Bool) (hc : c ∈ centerBox B)
    (hx : centerMap c ∈ normalizedBox 10 B)
    (hbase : decode b (centerMap c) = d)
    (hr : ∀ y : ℝ, |y| ≤ ε →
      back b (centerMap (bump c y)) s ∈ Subtype.val '' O ∧
        dist (centerMap (bump c y)) (centerMap c) < min 1 δ) :
    Nonempty (Pencil O d s δ ε) := by
  let f := fun y => decode b (centerMap (bump c y))
  have hg := center_good (E := ∅) (by norm_num) hc hx (notMem_empty _)
  have hc' (y) (hy : |y| ≤ ε) := shifted b hx (hr y hy).2
  have hw (y) (hy : |y| ≤ ε) :
      1 ≤ centerMap (bump c y) 0 ∧ 1 ≤ centerMap (bump c y) 1 ∧ 0 < centerMap (bump c y) 2 := by
    obtain ⟨hm,hu,hv⟩ := (hc' y hy).1
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨⟨f,c 0,c 1,c 2,c 3,?_,hg.2.1,hg.2.2.1,?_,?_,?_,?_,?_⟩⟩
  · simpa only [f,bump_zero] using hbase
  · intro y hy
    obtain ⟨hm,hu,hv⟩ := hw y hy
    exact (decode_smooth b hm hu hv).comp (f := fun z => centerMap (bump c z)) y
      (map_smooth.comp (bump_smooth c)).contDiffAt
  · intro y hy
    exact of_back (hr y hy).1
  · intro y hy
    obtain ⟨hm,hu,hv⟩ := hw y hy
    exact decode_ray b hm hu hv
  · intro y hy i
    obtain ⟨hm,hu,hv⟩ := hw y hy
    change 9 ≤ coord i (walls (orbit (decode b (centerMap (bump c y))).val 0))
    rw [decode_walls b hm hu hv]
    obtain ⟨h₁,h₂,h₃⟩ := (hc' y hy).1
    cases i
    · exact h₁
    · exact h₂
    · exact h₃
  · intro y hy
    rw [←hbase]
    exact (hc' y hy).2

/-- Uniform local realization of the pure initial angular variation.
Only the source needs to lie in the compact set. The lifted perturbations
may originate anywhere in the prescribed open set. -/
theorem uniform_back (hO : IsOpen O) (hD : IsCompact D) (hs : D ⊆ Subtype.val '' O)
    (hδ : 0 < δ) (B T U : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : Data) (s : ℝ), s ∈ Icc T U → flow (-s) d.val ∈ D →
      Free.Above 10 (walls (orbit d.val 0)) → (∀ i : Wall, coord i (walls (orbit d.val 0)) ≤ B) →
      Nonempty (Pencil O d s δ ε) := by
  obtain ⟨ε,hε,hr⟩ := uniform_radius hO hD hs hδ B T U
  refine ⟨ε,hε,?_⟩
  intro d s ht hd hl hu
  have hx := normalized hl hu
  obtain ⟨c,hc,he⟩ := center_of_normalized (by norm_num) hx
  let b := decide (0 < yy (stateOf d.val))
  have hb : 0 < yy (stateOf d.val) ↔ b = true := by simp [b]
  have hbase : decode b (centerMap c) = d := by rw [he,decode_signed d hb]
  have hd' : back b (centerMap c) s ∈ D := by rwa [back,hbase]
  exact pencil_of_shift b hc (he.symm ▸ hx) hbase (hr b c s hc ht hd')

theorem uniform_pencil (hO : IsOpen O) (hD : IsCompact D) (hs : D ⊆ Subtype.val '' O)
    (hδ : 0 < δ) (B T U : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : Data) (s : ℝ), x.val ∈ D → s ∈ Icc T U →
      Free.Above 10 (walls (orbit x.val s)) → (∀ i : Wall, coord i (walls (orbit x.val s)) ≤ B) →
      Nonempty (Pencil O (advance x s) s δ ε) := by
  obtain ⟨ε,hε,hr⟩ := uniform_back hO hD hs hδ B T U
  refine ⟨ε,hε,?_⟩
  intro x s hx ht hl hu
  apply hr (advance x s) s ht
  · change flow (-s) (flow s x.val) ∈ D
    rwa [←flow_add,add_neg_cancel,flow_zero]
  · rwa [run_advance,add_zero]
  · rwa [run_advance,add_zero]

end Bianchi32.Central

module
public import Bianchi32.FreeDifferential

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Scale the initial log differences by the duration bound H, retaining
unscaled velocities. Keeping these two sizes separate in the arrival
estimate prevents an extra factor of H in the normalized time derivative. -/

variable {a : Face} {p : Scale} {e d : Data} {c s M D : ℝ}

structure ScaledClose (p : Scale) (d e : Data) (D : ℝ) : Prop where
  pos : ∀ i, |coord i (walls (orbit d.val 0)) - coord i (walls (orbit e.val 0))| ≤ p.H*D
  dir : ∀ i, |coord i (vel (orbit d.val 0)) - coord i (vel (orbit e.val 0))| ≤ D

def distance (p : Scale) (d e : Data) :=
  max (maxGap (walls (orbit d.val 0)) (walls (orbit e.val 0)) / p.H)
    (maxGap (vel (orbit d.val 0)) (vel (orbit e.val 0)))

theorem Scale.long (p : Scale) : 2 ≤ p.H := by linarith only [p.size,p.horizon]

theorem distance_le : distance p d e ≤ D ↔ ScaledClose p d e D := by
  rw [distance,max_le_iff,div_le_iff₀ p.H_pos,mul_comm D,maxGap_le,maxGap_le]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.pos,h.dir⟩⟩

theorem ScaledClose.nonneg (hc : ScaledClose p d e D) : 0 ≤ D :=
  (abs_nonneg _).trans (hc.dir .frame1)

theorem ScaledClose.close (hc : ScaledClose p d e D) :
    Close (p.H*D) (orbit d.val 0) (orbit e.val 0) :=
  ⟨hc.pos,fun i => (hc.dir i).trans (le_mul_of_one_le_left hc.nonneg (by linarith [p.long]))⟩

theorem ScaledClose.prediction (hc : ScaledClose p d e D) (hs : s ∈ Icc 0 (2*p.H+2)) (i : Wall) :
    |coord i (Free.prediction d s) - coord i (Free.prediction e s)| ≤ 4*p.H*D := by
  rw [predict,predict,add_sub_add_comm,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hs.1]
  have hm : s ≤ 3*p.H := by linarith only [hs.2,p.long]
  linarith only [hc.pos i,mul_le_mul hm (hc.dir i) (abs_nonneg _) (by linarith [p.H_pos])]

namespace Window
variable (w : Window d a c (p.L/2) M p.B) (v : Window e a c (p.L/2) M p.B)
    (hm : M ≤ 2*p.H+2) (hc : ScaledClose p d e D)
include w v hm hc

theorem scaled_at_stop (i : Wall) :
    |coord i (walls (orbit d.val v.time)) - coord i (walls (orbit e.val v.time))| ≤ 5*p.H*D := by
  have ht : v.time ∈ Icc 0 (2*p.H+2) := ⟨v.time_mem.1,v.time_mem.2.trans hm⟩
  have hr := p.err_le ht.1 ht.2
  have hl := (loss_le (p.L/2) ht.1).trans hr
  have hh : ErrClose d e v.time v.time (rapid (p.L/2) v.time*(p.H*D)) :=
    stability w.level ht.1 (by linarith only [hl,p.err_small]) (w.within.mono v.time_mem.2)
      v.free hc.close
  have hx := abs_le.mp (hh.pos i)
  unfold posErr at hx
  have hy := abs_le.mp (hc.prediction ht i)
  have he := mul_le_of_le_one_left (mul_nonneg p.H_pos.le hc.nonneg)
    (show rapid (p.L/2) v.time ≤ 1 by linarith only [hr,p.err_small])
  rw [abs_le]
  constructor <;> linarith only [hx,hy,he]

theorem scaled_time : |w.time - v.time| ≤ 20*p.B*p.H*D := by
  have hn : |a.level d v.time - a.level e v.time| ≤ 2*(5*p.H*D) :=
    a.normal_bound (w.scaled_at_stop v hm hc)
  have hl := w.lower w.time_mem v.time_mem
  rw [w.hit.trans v.hit.symm,abs_sub_comm (a.level e v.time)] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) p.inv_pos.le)).trans_eq
    (by ring))

theorem scaled_error :
    ErrClose d e w.time v.time (21*p.err*p.B*p.H*D) := by
  have hd : 0 ≤ p.H*D := mul_nonneg p.H_pos.le hc.nonneg
  have ht := w.scaled_time v hm hc
  have lr : rapid (p.L/2) (2*p.H+2) ≤ 1/2 := by
    change p.err ≤ 1/2
    linarith only [p.err_small]
  have h := stability_stops w.level ⟨w.time_mem.1,w.time_mem.2.trans hm⟩
    ⟨v.time_mem.1,v.time_mem.2.trans hm⟩ lr w.free v.free hc.close
  have h1 := le_mul_of_one_le_left hd (show 1 ≤ p.B by linarith only [p.inverse])
  refine h.mono ?_
  change p.err * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left h1 p.err_pos.le,
    mul_le_mul_of_nonneg_left ht p.err_pos.le]

end Window
end Bianchi32.Free

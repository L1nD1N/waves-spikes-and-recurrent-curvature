module
public import Bianchi32.CentralLift

@[expose] public section
noncomputable section
namespace Bianchi32.Central
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport
open scoped Real Topology

open Occ

/-! Compactness is applied on the two signed sheets separately. The
backward flow on the whole compact set stays in the prescribed open set
under a uniform range of changes in the real angle. -/

variable {O : Set Data} {D : Set Vec} {T U δ : ℝ}

def bump (c : Center) (y : ℝ) : Center := ![c 0+y,c 1,c 2,c 3]

@[simp] theorem bump_zero (c : Center) : bump c 0 = c := by
  ext i
  fin_cases i <;> simp [bump]

theorem bump_cont : Continuous (fun z : Center × ℝ => bump z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [bump] <;> fun_prop

theorem bump_smooth (c : Center) : ContDiff ℝ ⊤ (bump c) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [bump] <;> fun_prop

theorem map_smooth : ContDiff ℝ ⊤ centerMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [centerMap,Transport.line,wave,mulW,ray,joint] <;> fun_prop

def back (b : Bool) (x : Vec) (s : ℝ) : Vec := flow (-s) (decode b x).val

theorem back_cont (b : Bool) : Continuous (fun z : Vec × ℝ => back b z.1 z.2) :=
  continuous_flow_joint.comp (f := fun z : Vec × ℝ => ((decode b z.1).val,-z.2)) (by fun_prop)

private theorem stay_aux (P : Center → ℝ → Vec) (R : Vec → ℝ → Vec)
    (hp : Continuous (fun z : Center × ℝ => P z.1 z.2))
    (hr : Continuous (fun z : Vec × ℝ => R z.1 z.2)) {V : Set Vec}
    (ho : IsOpen V) (hD : IsCompact D) (hs : D ⊆ V) (hδ : 0 < δ) (B T U : ℝ) :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ (c : Center) (s : ℝ), c ∈ centerBox B → s ∈ Icc T U →
      R (P c 0) s ∈ D → R (P c y) s ∈ V ∧ dist (P c y) (P c 0) < δ := by
  let K := (centerBox B ×ˢ Icc T U) ∩ (fun z : Center × ℝ => R (P z.1 0) z.2) ⁻¹' D
  have hp₀ : Continuous (fun z : Center × ℝ => P z.1 0) :=
    hp.comp (continuous_fst.prodMk continuous_const)
  have hc : Continuous (fun z : Center × ℝ => R (P z.1 0) z.2) :=
    hr.comp (hp₀.prodMk continuous_snd)
  have hK : IsCompact K :=
    ((compact_centerBox B).prod isCompact_Icc).inter_right (hD.isClosed.preimage hc)
  let N := {z : (Center × ℝ) × ℝ |
    R (P z.1.1 z.2) z.1.2 ∈ V ∧ dist (P z.1.1 z.2) (P z.1.1 0) < δ}
  have hN : IsOpen N := by
    have hc' : Continuous (fun z : (Center × ℝ) × ℝ => P z.1.1 z.2) :=
      hp.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hb : Continuous (fun z : (Center × ℝ) × ℝ => R (P z.1.1 z.2) z.1.2) :=
      hr.comp (hc'.prodMk (continuous_snd.comp continuous_fst))
    exact (ho.preimage hb).inter
      (isOpen_lt (hc'.dist (hp₀.comp continuous_fst)) (continuous_const (y := δ)))
  have he : K ×ˢ {(0:ℝ)} ⊆ N := by
    rintro ⟨⟨c,s⟩,y⟩ ⟨hk,hy⟩
    change y = 0 at hy
    change R (P c y) s ∈ V ∧ dist (P c y) (P c 0) < δ
    rw [hy,dist_self]
    exact ⟨hs hk.2,hδ⟩
  obtain ⟨u,v,_,hv,h₁,h₂,h₃⟩ := generalized_tube_lemma hK isCompact_singleton hN he
  filter_upwards [hv.mem_nhds (h₂ rfl)] with y hy
  intro c s h₄ hs' hb
  exact h₃ (show ((c,s),y) ∈ u ×ˢ v from ⟨h₁ ⟨⟨h₄,hs'⟩,hb⟩,hy⟩)

theorem stay_open (hO : IsOpen O) (hD : IsCompact D) (hs : D ⊆ Subtype.val '' O)
    (hδ : 0 < δ) (B T U : ℝ) :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ (b : Bool) (c : Center) (s : ℝ), c ∈ centerBox B → s ∈ Icc T U →
      back b (centerMap c) s ∈ D →
      back b (centerMap (bump c y)) s ∈ Subtype.val '' O ∧
        dist (centerMap (bump c y)) (centerMap c) < δ := by
  apply eventually_all.mpr
  intro b
  simpa only [bump_zero] using stay_aux (fun c y => centerMap (bump c y)) (back b)
    (map_smooth.continuous.comp bump_cont) (back_cont b)
    (data_open.isOpenMap_subtype_val _ hO) hD hs hδ B T U

theorem uniform_radius (hO : IsOpen O) (hD : IsCompact D) (hs : D ⊆ Subtype.val '' O)
    (hδ : 0 < δ) (B T U : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b : Bool) (c : Center) (s : ℝ), c ∈ centerBox B → s ∈ Icc T U →
      back b (centerMap c) s ∈ D → ∀ y : ℝ, |y| ≤ ε →
      back b (centerMap (bump c y)) s ∈ Subtype.val '' O ∧
        dist (centerMap (bump c y)) (centerMap c) < min 1 δ := by
  have h := stay_open hO hD hs (lt_min zero_lt_one hδ) B T U
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨ε,hε,?_⟩
  intro b c s hc hτ hb y hy
  exact he (show y ∈ Metric.closedBall (0:ℝ) ε by simpa [Metric.mem_closedBall, Real.dist_eq] using hy)
    b c s hc hτ hb

end Bianchi32.Central

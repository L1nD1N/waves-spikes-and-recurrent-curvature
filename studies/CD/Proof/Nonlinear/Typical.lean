module
public import Nonlinear.Capture
public import Nonlinear.Seed
public import Bianchi32.Statement

@[expose] public section
noncomputable section
namespace Nonlinear
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter MeasureTheory
open scoped Topology

/-! Selection of three limiting states before any deformation parameter
or observation curve has been chosen. -/

def frameCenter (b : ℝ) : State := ![0,0,0,b,0,0]

def Approaches (x : Vec) (q : State) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun j => orbit x (t j)) atTop (𝓝 q)

structure Typical (x : Vec) : Prop where
  positive : x ∈ positiveData
  crossing : ∃ t q, Repeated.Returns x t q
  kasner : Approaches x Trap.sharp
  turn : ∃ b, (b = 1 ∨ b = -1) ∧ Approaches x (frameCenter b)

theorem sample {x : Vec} {q : State} (h : q ∈ omegaSet (orbit x)) :
    Approaches x q := by
  change MapClusterPt q atTop (orbit x) at h
  obtain ⟨t,ht,hl⟩ := h.exists_seq_tendsto
  exact ⟨t,hl,ht⟩

theorem typical : ∀ᵐ x ∂volume, x ∈ luData → Typical x := by
  filter_upwards [Repeated.returns,typical_attractor] with x hr ha hx
  obtain ⟨t,q,r⟩ := hr hx
  have he := ha hx
  refine ⟨r.positive,⟨t,q,r⟩,sample ?_,?_⟩
  · have hs : Trap.sharp ∈ singles := by
      rw [singles_exact]
      norm_num [Trap.sharp,space,gauss,codazzi,Real.sq_sqrt]
    rw [← he] at hs
    rcases hs with h | ⟨y,hy,hy'⟩
    · exact h
    · have h : Bianchi51.flip Trap.sharp = Trap.sharp := by
        norm_num [Bianchi51.flip,Trap.sharp]
      rwa [←h,←hy',flip_twice]
  · have hs : frameCenter 1 ∈ singles := by
      rw [singles_exact]
      norm_num [frameCenter,space,gauss,codazzi]
    rw [← he] at hs
    rcases hs with h | ⟨y,hy,hy'⟩
    · exact ⟨1,Or.inl rfl,sample h⟩
    · have h : Bianchi51.flip (frameCenter 1) = frameCenter (-1) := by
        norm_num [Bianchi51.flip,frameCenter]
      refine ⟨-1,Or.inr rfl,sample ?_⟩
      rwa [←h,←hy',flip_twice]

theorem Typical.clock {x : Vec} (h : Typical x) :
    Tendsto (Sclock x) atTop atTop := by
  obtain ⟨T,q,r⟩ := h.crossing
  have hm : Monotone (Sclock x) := by
    refine monotone_of_deriv_nonneg (fun t => (derivSclock x t).differentiableAt) ?_
    intro t
    rw [(derivSclock x t).deriv,radial]
    positivity
  apply tendsto_atTop.2
  intro b
  obtain ⟨j,hj⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (T j)] with t ht
  exact hj.le.trans ((r.index j).trans (hm ht))

end Nonlinear

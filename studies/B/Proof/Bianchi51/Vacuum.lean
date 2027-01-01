module
public import Bianchi51.Minimal
public import Bianchi51.HHW

@[expose] public section
noncomputable section
namespace Bianchi51.HHW
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

open BianchiZero (State space)
open BianchiAttractor MeasureTheory

/-- The measure formulation of the vacuum equality (5.6), expressed
entirely in HHW coordinates with their forward time convention. -/
theorem vacuum_attractor : essentialHHW = target := transfer essential_attractor

/-! A scope check. The Robinson--Trautman equilibrium precludes
interpreting this as a theorem for every initial state. -/
def rtLU : State := ![0,2/3,Real.sqrt (5/27),0,0,Real.sqrt (2/3)]
def rt : State := invL rtLU

private theorem rt_space : rtLU ∈ space := by
  constructor <;> norm_num [BianchiZero.gauss,BianchiZero.codazzi,rtLU,div_pow, Real.sq_sqrt]

private theorem rt_field : BianchiZero.field rtLU = 0 := by
  ext i
  fin_cases i <;> norm_num [BianchiZero.field,BianchiZero.radial,rtLU,div_pow, Real.sq_sqrt]

/-- At the RT point both diagnostics vanish and the HHW scale variable
is positive. It is an interior, stationary physical solution. -/
theorem equilibrium_scope :
    rt ∈ initialSector ∧ 0 < rt 2 ∧ delta rt = 0 ∧ Solution (fun _ => rt) ∧ rt ∉ target := by
  have hv : Vacuum rt := (space_iff _).mp (by rw [rt,L_invL]; exact rt_space)
  have he : field rt = 0 := by
    apply coordinates.injective
    change L (field rt) = coordinates 0
    rw [map_zero,L_field hv.1,rt,L_invL,rt_field,neg_zero]
  have hw : 0 < rt 2 := by change 0 < Real.sqrt (5/27); positivity
  have ha : 0 < rt 5 := by change 0 < Real.sqrt (2/3)/2; positivity
  refine ⟨⟨hv,ha,hw.le⟩,hw,by simp [rt,invL,state,rtLU,delta],?_,?_⟩
  · intro t
    exact ⟨hv,by rw [he]; exact hasDerivAt_const _ _⟩
  · exact fun h => ha.ne' ((target_delta _).mp h).2.2.1

theorem full_family_can_exceed :
    volume {x : Vec | x ∈ luData ∧ invL (stateOf x) ∉ (univ : Set State)} = 0 ∧
    ¬ pastFrom univ ⊆ target := by
  obtain ⟨hi,_,_,hs,hn⟩ := equilibrium_scope
  refine ⟨by simp,fun h => hn (h ?_)⟩
  exact ⟨fun _ => rt,⟨hi,mem_univ _⟩,hs,tendsto_const_nhds.mapClusterPt⟩

end Bianchi51.HHW

module
public import Bianchi32.AimedPencil
public import Bianchi32.Chamber

@[expose] public section
noncomputable section
namespace Bianchi32.Transport
open Chamber Flight Filter Set

/-- Each regular pencil in an arbitrary positive data set continues to the
families of exact states on both sides of the target vertex. The angular
interval may depend on the chosen translate, and the time scale may also
depend on the requested precision and offset. -/
theorem continuation : Continuation := by
  obtain ⟨E,hE,H⟩ := aiming
  refine ⟨E,hE,?_⟩
  intro O _ _ u w hu hw beam
  obtain ⟨a,b,c,d,t,l,r,he,hc,hl,hr,hk⟩ := H u w hu hw
  refine ⟨a,b,c,d,t,l,r,he,hc,hl,hr,?_⟩
  filter_upwards [hk] with k h _ hQ
  exact approximable beam hQ h

end Bianchi32.Transport

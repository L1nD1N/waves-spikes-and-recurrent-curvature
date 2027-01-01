module
public import Nonlinear.Beam
public import Nonlinear.Land
public import Repeated.Late

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter
open scoped Topology

open Nonlinear.Trap MeasureTheory

/-! The separatrix in the original ratio chart. No change of the
orbit or reset of the time origin is made in defining the basin. -/

def Quiet (x : BianchiAttractor.Vec) := Tendsto (orbit x) atTop (𝓝 sharp)

def IntervalCapture : Prop :=
  ∀ {l r : ℝ} {d : Icc l r → Data} {δ : ℝ}, Continuous d → 0 < δ → δ ≤ 1 / 5 →
    (∀ i, Ready δ (orbit (d i).val 0)) → ∀ {i j : Icc l r},
    δ ≤ score (orbit (d i).val 0) → score (orbit (d j).val 0) ≤ -δ →
    ∃ k, Quiet (d k).val

theorem density_of_capture (pass : IntervalCapture) :
    Dense {x : Data | Quiet x.val} := by
  rw [dense_iff_inter_open]
  intro O ho hn
  obtain ⟨l,r,hl,hr,ha,⟨B⟩⟩ := obtain_beam ho hn landable_nhds
  obtain ⟨n,p,hp⟩ := land hl hr ha B.cf B.grow B.enter (fun hd hδ hs he => pass hd hδ hs he)
  obtain ⟨x,hx,t,_,ht⟩ := B.late n p
  refine ⟨x,hx,?_⟩
  have hh := hp.comp (tendsto_atTop_add_const_left _ (-t) tendsto_id)
  change Tendsto (orbit x.val) atTop (𝓝 sharp)
  simpa [Function.comp_def,ht,ratio_shift] using hh

theorem excludes_return {x : BianchiAttractor.Vec} {T : ℕ → ℝ} {q : State}
    (hr : Repeated.Returns x T q) : ¬Quiet x := by
  intro h
  have h₀ : Tendsto (fun n => orbit x (T n) 0) atTop (𝓝 (sharp 0)) :=
    (continuous_apply 0).continuousAt.tendsto.comp (h.comp hr.late)
  have h₁ : Tendsto (fun n => orbit x (T n) 0) atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hr.cut n).symm))
  have he := tendsto_nhds_unique h₀ h₁
  norm_num [sharp] at he

theorem null_basin : volume {x | x ∈ luData ∧ Quiet x} = 0 := by
  apply measure_mono_null (t := {x | ¬ (x ∈ luData → ∃ T q, Repeated.Returns x T q)})
    _ (ae_iff.mp Repeated.returns)
  rintro x ⟨hx,h⟩ hc
  obtain ⟨T,q,hr⟩ := hc hx
  exact excludes_return hr h

end Nonlinear.Gate

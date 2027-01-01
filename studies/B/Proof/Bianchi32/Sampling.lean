module
public import Bianchi32.QuantFixed
public import Bianchi32.QuantOrient
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
noncomputable section
namespace Bianchi32.Transport
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Quant
open scoped Topology Real

/-! The selection argument has already taken place in the four-dimensional
data space, before the final curve is moved. Thus a deterministic statement
is available, with no exceptional outcome remaining. -/

theorem direct_arcs {O : Set Data} (ho : IsOpen O) (hn : O.Nonempty)
    {E : Set ℝ} (he : E.Countable) :
    ∃ (C : Set Center) (A R : ℝ), IsCompact C ∧ (∀ c ∈ C, Good E c) ∧
      0 < A ∧ 0 < R ∧ ∀ K : ℕ, 0 < K → ∃ c ∈ C, Nonempty (Arc O K c A R) := by
  obtain ⟨W⟩ := Occ.exists_window ho hn
  obtain ⟨l,C,hc,hg,H⟩ := exists_ladder W he
  obtain ⟨ρ,hρ,ht⟩ := Central.Final.terminal hc hg
  obtain ⟨δ,hδ,hw⟩ := terminal_family l ho (C := C) ht hρ
  have hr := viewRadius_pos l hδ hρ
  have hb := viewConstant_big hρ
  have hC := zero_lt_one.trans_le hb
  refine ⟨C,1000*viewConstant ρ,viewRadius l δ ρ,hc,hg,by positivity,hr,?_⟩
  intro K hK
  obtain ⟨c,hc',⟨h⟩⟩ := H K
  obtain ⟨r,D,f,h₁,h₂,hd,hf,⟨A⟩⟩ := hw h hc'
  have hu : (K:ℝ) < l.t K := by linarith only [late_scale l K,l.tp K]
  exact ⟨c,hc',arc_of_abs hK hu h₁ hr hb A.center hf.data_cont
    (fun x hx => ⟨hf.late x hx,A.ray x hx⟩) (hf.direct A hρ h₁ h₂ hd)⟩

/-- All exceptional sets have already been removed by the deterministic
selection in Occ.select. The probability interface can therefore use a
constant outcome, with no further deletions. -/
theorem sampling : Sampling := by
  intro O ho hn E he
  obtain ⟨C,A,R,hc,hg,ha,hr,H⟩ := direct_arcs ho hn he
  refine ⟨C,A,R,0,0,hc,hg,ha,hr,le_rfl,le_rfl,zero_lt_one,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with K hk
  let μ : Measure Sample := Measure.dirac 0
  refine ⟨μ,fun _ => ∅,∅,by unfold μ; infer_instance,?_,?_,fun _ _ _ => H K hk⟩
  · intro i hi; simp
  · simp

end Bianchi32.Transport


module
public import Bianchi32.ChamberBase

@[expose] public section
noncomputable section
namespace Bianchi32.Flight
open BianchiZero BianchiPast BianchiAttractor Filter Chamber
open scoped Topology

theorem r_pos (d : Data) (t : ℝ) : 0 < orbit d.val t 2 := by
  apply (orbit_path _).positive 2 K ck (fun q => rfl) _ t
  rw [orbit_zero]
  exact mul_pos (weight_pos _) d.property

def advance (d : Data) (t : ℝ) : Data :=
  ⟨ratios (orbit d.val t), div_pos (r_pos d t) (a_pos (orbit_path _) (orbit_pos _) t)⟩

@[simp] theorem run_advance (d : Data) (s t : ℝ) :
    orbit (advance d s).val t = orbit d.val (s+t) := ratio_shift _ _ _

structure Scales (T L : ℕ → ℝ) : Prop where
  top : Tendsto T atTop atTop
  cut : Tendsto L atTop atTop
  small : Tendsto (fun n => L n / T n) atTop (𝓝 0)
  rapid : ∀ j : ℕ, Tendsto (fun n => T n ^ j * Real.exp (-L n)) atTop (𝓝 0)

structure AtRay (d : ℕ → Data) (T : ℕ → ℝ) (Y P : W) : Prop where
  logs : ∀ i : Wall, Tendsto (fun n => coord i (walls (orbit (d n).val 0)) / T n) atTop
    (𝓝 (coord i Y))
  x : Tendsto (fun n => orbit (d n).val 0 0) atTop (𝓝 (X P))
  z : Tendsto (fun n => orbit (d n).val 0 1) atTop (𝓝 (Z P))

def Clear (d : ℕ → Data) (L : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ i : Wall, L n ≤ coord i (walls (orbit (d n).val 0))

def Pass (i : Wall) : Prop :=
  ∀ {d : ℕ → Data} {T L : ℕ → ℝ} {Y P : W},
    Scales T L → AtRay d T Y P → Regular P → Regular (unitDir (reflect i P)) →
    coord i P < 0 → coord i Y = 0 → (∀ j : Wall, j ≠ i → 0 < coord j Y) →
    (∀ᶠ n in atTop, coord i (walls (orbit (d n).val 0)) = L n) →
    ∃ t : ℕ → ℝ, Tendsto (fun n => t n / T n) atTop (𝓝 0) ∧
      Clear (fun n => advance (d n) (t n)) L ∧
      AtRay (fun n => advance (d n) (t n)) T Y (unitDir (reflect i P))

def Enter : Prop :=
  ∀ {d : ℕ → Data} {T L : ℕ → ℝ} {Y P : W} {i : Wall} {h : ℝ},
    Scales T L → AtRay d T Y P → Clear d L → Regular P →
    0 < h → coord i P < 0 → coord i (joint Y P h) = 0 →
    (∀ j : Wall, j ≠ i → 0 < coord j (joint Y P h)) →
    ∃ t : ℕ → ℝ, Tendsto (fun n => t n / T n) atTop (𝓝 h) ∧
      AtRay (fun n => advance (d n) (t n)) T (joint Y P h) P ∧
      ∀ᶠ n in atTop, coord i (walls (orbit (d n).val (t n))) = L n

def Finish : Prop :=
  ∀ {d : ℕ → Data} {T L t : ℕ → ℝ} {Y P : W} {h : ℝ},
    Scales T L → AtRay d T Y P → Clear d L → Regular P →
    0 < h → Inside (joint Y P h) → Tendsto (fun n => t n / T n) atTop (𝓝 h) →
    AtRay (fun n => advance (d n) (t n)) T (joint Y P h) P

end Bianchi32.Flight

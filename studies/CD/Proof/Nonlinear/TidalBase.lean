module

public import Nonlinear.Asymptotic
public import Transition.CurvedBase

/-! Areal variables for the scaled electric and magnetic curvature matrices. -/

@[expose] public section
noncomputable section

namespace Nonlinear

def transformedJet (x : Bianchi32.Data) (ε t ξ : ℝ) : Transition.Curved.Jet :=
  (reading x ε t ξ, -Real.sqrt (seedBase x t).N,
    Ehlers.spinRate (Ehlers.phase ε (seedGroupZ x t ξ))
      (Ehlers.T (seedBase x t).U) (seedBase x t).U
      ((-(seedBase x t).c) • (seedBase x t).B))

def limitJet (q : BianchiZero.State) (h : ℂ) : Transition.Curved.Jet :=
  (Ehlers.spin h (Repeated.vi q).U, 0,
    Ehlers.spinRate h (Ehlers.T (Repeated.vi q).U) (Repeated.vi q).U 0)

end Nonlinear


module

public import QS.Defs.QuasisymmetricFilling
public import QS.Defs.RegularBand

@[expose] public section

namespace QS

open scoped ContDiff

/-- Every joint chart is smooth, the current is tangent, and the punctured
filling is a regular band with pressure constant on each level. The label
interval starts at zero.
See `statements/FillingBand.md`. -/
def FillingBand : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ),
    IsQuasisymmetricFilling U Γ B p s →
      let V := U \ Γ
      let J := s '' V
      IsEquilibrium U B p ∧
      (∀ t ∈ J, ∀ X : ℝ × ℝ → E3, IsJointChart (leaf V s t) B s X → ContDiff ℝ ∞ X) ∧
      (∀ x ∈ V, inner ℝ (curl B x) (gradient s x) = 0) ∧
      (∃ c : ℝ, 0 < c ∧ J = Set.Ioo 0 c) ∧
      IsRegularBand V B p s J ∧ HasJointCharts V B s J

end QS

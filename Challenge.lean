import DESTHU.Specification
set_option autoImplicit false
namespace DESTHU
-- Frozen statement fixture only. Never imported by the solution.
theorem core_topos {X : Type} [Nonempty X] (m r : X → X → Prop) (T : Core m r) :
    ToposWithNNO m r ∧ (¬ ∃ a, ∀ x, m x a ↔ HU m r x) := by
  sorry

theorem extension_topos {X : Type} [Nonempty X] (m r : X → X → Prop) (T : FullExtension m r) :
    ToposWithNNO m r ∧ (¬ ∃ a, ∀ x, m x a ↔ HU m r x) := by
  sorry
end DESTHU

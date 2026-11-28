import DESTHU.FiniteLimits
import DESTHU.LanguageAudit
set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHU
-- All structures occur in a single arbitrary model; no existence of a model
-- of the stronger theory is assumed or asserted as a Lean theorem here.
theorem core_topos {X : Type} [Nonempty X] (m r : X → X → Prop) (T : Core m r) :
    ToposWithNNO m r ∧ (¬ ∃ a, ∀ x, m x a ↔ HU m r x) := by
  exact ⟨⟨category_exists T,terminal_exists T,products_exist T,equalizers_exist T,
    exponentials_exist T,classifier_exists T,nno_exists T⟩,no_internal_HU_set T⟩

theorem extension_topos {X : Type} [Nonempty X] (m r : X → X → Prop) (T : FullExtension m r) :
    ToposWithNNO m r ∧ (¬ ∃ a, ∀ x, m x a ↔ HU m r x) :=
  core_topos m r T.1
end DESTHU

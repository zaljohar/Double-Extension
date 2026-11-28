import DESTHU.Specification
set_option autoImplicit false
namespace DESTHU
universe u
variable {X : Type u}
theorem firstOnly_independent (m r s : X → X → Prop) (p : Formula) (h : p.firstOnly) (v : Nat → X) :
    p.eval m r v ↔ p.eval m s v := by
  induction p generalizing v with
  | eq i j => rfl
  | mem i j => rfl
  | mem2 i j => exact False.elim h
  | bot => rfl
  | neg p ih => exact not_congr (ih h v)
  | and p q ihp ihq => exact and_congr (ihp h.1 v) (ihq h.2 v)
  | or p q ihp ihq => exact or_congr (ihp h.1 v) (ihq h.2 v)
  | imp p q ihp ihq => exact imp_congr (ihp h.1 v) (ihq h.2 v)
  | iff p q ihp ihq => exact iff_congr (ihp h.1 v) (ihq h.2 v)
  | all i p ih => exact forall_congr' (fun x => ih h (upd v i x))
  | ex i p ih => exact exists_congr (fun x => ih h (upd v i x))
end DESTHU

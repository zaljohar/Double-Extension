import DESTHU.Diagrams
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

set_option autoImplicit false

namespace DESTHU.HUArrow
open CategoryTheory CategoryTheory.Limits

universe u
variable {X : Type u} [Nonempty X] {m r : X → X → Prop} (T : Core m r)

theorem hasFiniteLimits : @HasFiniteLimits (HUObject m r) (category T) := by
  letI := category T
  obtain ⟨one,hone,hterminal⟩ := terminal_exists T
  let one' : HUObject m r := ⟨one,hone⟩
  letI (d : HUObject m r) : Nonempty (d ⟶ one') := by
    obtain ⟨f,hf,_⟩ := hterminal d.val d.property
    exact ⟨⟨f,hf⟩⟩
  letI (d : HUObject m r) : Subsingleton (d ⟶ one') := by
    obtain ⟨f,_,hu⟩ := hterminal d.val d.property
    exact ⟨fun g h => Subtype.ext ((hu g.val g.property).trans (hu h.val h.property).symm)⟩
  letI : HasTerminal (HUObject m r) := hasTerminal_of_unique one'
  letI {a b : HUObject m r} : HasLimit (pair a b) := by
    obtain ⟨c,l,k,_,hu⟩ := categorical_products T a b
    let lift (s : BinaryFan a b) := (hu s.pt s.fst s.snd).exists.choose
    exact HasLimit.mk ⟨BinaryFan.mk l k, BinaryFan.isLimitMk lift
      (fun s => (hu s.pt s.fst s.snd).exists.choose_spec.1)
      (fun s => (hu s.pt s.fst s.snd).exists.choose_spec.2)
      (fun s h h₁ h₂ => (hu s.pt s.fst s.snd).unique ⟨h₁,h₂⟩
        (hu s.pt s.fst s.snd).exists.choose_spec)⟩
  letI : HasBinaryProducts (HUObject m r) := hasBinaryProducts_of_hasLimit_pair (HUObject m r)
  letI {a b : HUObject m r} {f g : a ⟶ b} : HasLimit (parallelPair f g) := by
    obtain ⟨e,i,hi,hu⟩ := categorical_equalizers T a b f g
    exact HasLimit.mk ⟨Fork.ofι i hi, Fork.IsLimit.ofExistsUnique
      (fun s => hu s.pt s.ι s.condition)⟩
  letI : HasEqualizers (HUObject m r) := hasEqualizers_of_hasLimit_parallelPair (HUObject m r)
  letI : HasFiniteProducts (HUObject m r) := hasFiniteProducts_of_has_binary_and_terminal
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

end DESTHU.HUArrow

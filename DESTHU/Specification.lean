import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace DESTHU

-- Named variables, with lexical binding and standard assignment semantics.
inductive Formula where
  | eq : Nat → Nat → Formula
  | mem : Nat → Nat → Formula
  | mem2 : Nat → Nat → Formula
  | bot : Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | iff : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  | ex : Nat → Formula → Formula

def Formula.firstOnly : Formula → Prop
  | .mem2 _ _ => False
  | .neg p | .all _ p | .ex _ p => p.firstOnly
  | .and p q | .or p q | .imp p q | .iff p q => p.firstOnly ∧ q.firstOnly
  | _ => True

def upd {X : Type u} (v : Nat → X) (i : Nat) (x : X) : Nat → X :=
  fun j => if j = i then x else v j

def Formula.eval {X : Type u} (m r : X → X → Prop) : Formula → (Nat → X) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => m (v i) (v j)
  | .mem2 i j, v => r (v i) (v j)
  | .bot, _ => False
  | .neg p, v => ¬ p.eval m r v
  | .and p q, v => p.eval m r v ∧ q.eval m r v
  | .or p q, v => p.eval m r v ∨ q.eval m r v
  | .imp p q, v => p.eval m r v → q.eval m r v
  | .iff p q, v => p.eval m r v ↔ q.eval m r v
  | .all i p, v => ∀ x, p.eval m r (upd v i x)
  | .ex i p, v => ∃ x, p.eval m r (upd v i x)

variable {X : Type u}
def Uniform (m r : X → X → Prop) (a : X) : Prop := ∀ x, m x a ↔ r x a
def Sub (m : X → X → Prop) (a b : X) : Prop := ∀ x, m x a → m x b
def Trans (m : X → X → Prop) (a : X) : Prop := ∀ x y, m x y → m y a → m x a
def Zero (m : X → X → Prop) (z : X) : Prop := ∀ x, ¬ m x z
def Succ (m : X → X → Prop) (a b : X) : Prop := ∀ x, m x b ↔ m x a ∨ x = a
def Ind (m : X → X → Prop) (z a : X) : Prop := m z a ∧ ∀ n, m n a → ∃ s, Succ m n s ∧ m s a
def NatPred (m : X → X → Prop) (z n : X) : Prop := ∀ a, Ind m z a → m n a

def HU (m r : X → X → Prop) (a : X) : Prop :=
  Uniform m r a ∧ ∃ t, Trans m t ∧ (∀ x, m x t → Uniform m r x) ∧ Sub m a t

def UP (m r : X → X → Prop) : Prop := ∀ a, Uniform m r a →
  ∃ p, Uniform m r p ∧ ∀ x, m x p ↔ Sub m x a

-- Only a sufficient fragment of DEST is used: both extensionalities, the
-- first-language comprehension scheme, relational induction (B5), and UC2.
-- No full semantic separation or external induction is assumed.
structure Core (m r : X → X → Prop) : Prop where
  ext1 : ∀ a b, (∀ x, m x a ↔ m x b) → a = b
  ext2 : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  comp : ∀ (p : Formula), p.firstOnly → ∀ v : Nat → X,
    ∃ a, ∀ x, r x a ↔ p.eval m r (upd v 0 x)
  induction5 : ∀ (p : Formula) (v : Nat → X) (z : X), Zero m z →
    p.eval m r (upd v 0 z) →
    (∀ n s, NatPred m z n → Succ m n s → p.eval m r (upd v 0 n) → p.eval m r (upd v 0 s)) →
    ∀ n, NatPred m z n → p.eval m r (upd v 0 n)
  uc2 : ∀ a, (∀ x, r x a → Uniform m r x) → Uniform m r a

-- Free occurrences, with shadowing at named quantifiers.
def Formula.free (i : Nat) : Formula → Prop
  | .eq j k | .mem j k | .mem2 j k => i = j ∨ i = k
  | .bot => False
  | .neg p => p.free i
  | .and p q | .or p q | .imp p q | .iff p q => p.free i ∨ q.free i
  | .all j p | .ex j p => i ≠ j ∧ p.free i

def UniformityScheme (m r : X → X → Prop) : Prop :=
  ∀ (p : Formula), p.firstOnly → ∀ (v : Nat → X) (a : X),
    (∀ i, p.free i → i ≠ 0 → Uniform m r (v i)) →
    (∀ x, r x a ↔ p.eval m r (upd v 0 x)) → ¬ r a a → Uniform m r a

-- U(V), UP and the base uniformity scheme are not needed in the proof.
def FullExtension (m r : X → X → Prop) : Prop :=
  Core m r ∧ UniformityScheme m r ∧ (∃ v, Uniform m r v ∧ ∀ x, m x v) ∧ UP m r

-- Relational Kuratowski pair (all operations are first-language operations).
def Double (m : X → X → Prop) (p x y : X) : Prop := ∀ t, m t p ↔ t = x ∨ t = y
def Pair (m : X → X → Prop) (p x y : X) : Prop :=
  ∃ s t, Double m s x x ∧ Double m t x y ∧ Double m p s t

def Edge (m : X → X → Prop) (g x y : X) : Prop := ∃ p, m p g ∧ Pair m p x y

def Product (m : X → X → Prop) (a b c : X) : Prop :=
  ∀ p, m p c ↔ ∃ x y, m x a ∧ m y b ∧ Pair m p x y

def Map (m : X → X → Prop) (a b g : X) : Prop :=
  (∀ p, m p g → ∃ x y, m x a ∧ m y b ∧ Pair m p x y) ∧
  (∀ x, m x a → ∃ y, m y b ∧ Edge m g x y) ∧
  (∀ x y z, Edge m g x y → Edge m g x z → y = z)

def Hom (m r : X → X → Prop) (a b g : X) : Prop := HU m r g ∧ Map m a b g

def Powers (m : X → X → Prop) (a b : X) : Prop := ∀ x, m x b ↔ Sub m x a

def Exponential (m : X → X → Prop) (a b e : X) : Prop := ∀ g, m g e ↔ Map m a b g

-- Independent extensional endpoints, using internal coded functions only.
def ClosedRel (m : X → X → Prop) (w a z b f g : X) : Prop :=
  Edge m g z b ∧ ∀ n s x y, m n w → m s w → m x a → m y a →
    Succ m n s → Edge m g n x → Edge m f x y → Edge m g s y

def LeastRel (m : X → X → Prop) (w a z b f n x : X) : Prop :=
  ∀ g, ClosedRel m w a z b f g → Edge m g n x

end DESTHU

namespace DESTHU
variable {X : Type u}
-- Equations between compositions are expressed extensionally on their edges.
def Rep (m : X → X → Prop) (a b g : X) (R : X → X → Prop) : Prop :=
  ∀ x y, Edge m g x y ↔ m x a ∧ m y b ∧ R x y

def InjectiveGraph (m : X → X → Prop) (g : X) : Prop :=
  ∀ x x' y, Edge m g x y → Edge m g x' y → x = x'

def Monic (m r : X → X → Prop) (a b g : X) : Prop :=
  ∀ d f h, HU m r d → Hom m r d a f → Hom m r d a h →
    (∀ t x x' y y', Edge m f t x → Edge m h t x' → Edge m g x y → Edge m g x' y' → y = y') → f = h

def CategorySpec (m r : X → X → Prop) : Prop :=
  (∀ a, HU m r a → ∃! g, Hom m r a a g ∧ Rep m a a g (· = ·)) ∧
  (∀ a b c f g, HU m r a → HU m r b → HU m r c → Hom m r a b f → Hom m r b c g →
    ∃! h, Hom m r a c h ∧ Rep m a c h (fun x z => ∃ y, m y b ∧ Edge m f x y ∧ Edge m g y z))

def TerminalSpec (m r : X → X → Prop) : Prop :=
  ∃ one, HU m r one ∧ ∀ a, HU m r a → ∃! g, Hom m r a one g

def ProductSpec (m r : X → X → Prop) : Prop :=
  ∀ a b, HU m r a → HU m r b → ∃ c l k,
    HU m r c ∧ Product m a b c ∧ Hom m r c a l ∧ Hom m r c b k ∧
    Rep m c a l (fun p x => ∃ y, m y b ∧ Pair m p x y) ∧
    Rep m c b k (fun p y => ∃ x, m x a ∧ Pair m p x y) ∧
    ∀ d f g, HU m r d → Hom m r d a f → Hom m r d b g →
      ∃! h, Hom m r d c h ∧ Rep m d c h (fun t p => ∃ x y, Edge m f t x ∧ Edge m g t y ∧ Pair m p x y)

def EqualizerSpec (m r : X → X → Prop) : Prop :=
  ∀ a b f g, HU m r a → HU m r b → Hom m r a b f → Hom m r a b g →
    ∃ e i, HU m r e ∧ Hom m r e a i ∧ Rep m e a i (· = ·) ∧
      (∀ x, m x e ↔ m x a ∧ ∃ y, Edge m f x y ∧ Edge m g x y) ∧
      ∀ d h, HU m r d → Hom m r d a h →
        (∀ t x, Edge m h t x → ∃ y, Edge m f x y ∧ Edge m g x y) →
        ∃! k, Hom m r d e k ∧ ∀ t x, Edge m k t x ↔ Edge m h t x

def ExpSpec (m r : X → X → Prop) : Prop :=
  ∀ a b, HU m r a → HU m r b → ∃ e c ev,
    HU m r e ∧ Exponential m a b e ∧ HU m r c ∧ Product m e a c ∧ Hom m r c b ev ∧
    Rep m c b ev (fun p y => ∃ k x, Pair m p k x ∧ Edge m k x y) ∧
    ∀ d da h, HU m r d → HU m r da → Product m d a da → Hom m r da b h →
      ∃! k, Hom m r d e k ∧ Rep m d e k (fun t g => ∀ x y, m x a →
        (Edge m g x y ↔ ∃ p, Pair m p t x ∧ Edge m h p y))

def ClassifierSpec (m r : X → X → Prop) : Prop :=
  ∃ z o two one tr, HU m r two ∧ HU m r one ∧ z ≠ o ∧
    Double m two z o ∧ Double m one o o ∧ Hom m r one two tr ∧ Rep m one two tr (fun _ y => y = o) ∧
    ∀ a b i, HU m r a → HU m r b → Hom m r a b i → Monic m r a b i →
      ∃! chi, Hom m r b two chi ∧
        Rep m b two chi (fun y v => ((∃ x, Edge m i x y) ∧ v = o) ∨ ((¬ ∃ x, Edge m i x y) ∧ v = z)) ∧
        ∀ d h, HU m r d → Hom m r d b h → (∀ t y, Edge m h t y → Edge m chi y o) →
          ∃! k, Hom m r d a k ∧ Rep m d a k (fun t x => ∃ y, Edge m h t y ∧ Edge m i x y)

def NNOSpec (m r : X → X → Prop) : Prop :=
  ∃ z w one zero s, Zero m z ∧ HU m r w ∧ (∀ n, m n w ↔ NatPred m z n) ∧ Ind m z w ∧
    HU m r one ∧ Double m one z z ∧ Hom m r one w zero ∧ Rep m one w zero (fun _ y => y = z) ∧
    Hom m r w w s ∧ Rep m w w s (Succ m) ∧
    ∀ a b f, HU m r a → m b a → Hom m r a a f →
      ∃! g, Hom m r w a g ∧ ClosedRel m w a z b f g

def ToposWithNNO (m r : X → X → Prop) : Prop :=
  CategorySpec m r ∧ TerminalSpec m r ∧ ProductSpec m r ∧ EqualizerSpec m r ∧ ExpSpec m r ∧ ClassifierSpec m r ∧ NNOSpec m r
end DESTHU

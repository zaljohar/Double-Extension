import DESTHU.Specification

set_option autoImplicit false

set_option maxHeartbeats 0

namespace DESTHU

universe u

variable {X : Type u} [ne : Nonempty X] {m r : X → X → Prop} (T : Core m r)

def formula_empty : Formula := .bot

include ne T in
theorem c_empty : ∃ obj, ∀ x, r x obj ↔ False := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_empty (by simp [formula_empty, Formula.firstOnly]) (fun i => Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_empty, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_copy : Formula := (.mem 0 1)

include ne T in
theorem c_copy (a : X) : ∃ obj, ∀ x, r x obj ↔ (m x a) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_copy (by simp [formula_copy, Formula.firstOnly]) (fun i => if i = 1 then a else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_copy, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_double : Formula := (.or (.eq 0 1) (.eq 0 2))

include ne T in
theorem c_double (a b : X) : ∃ obj, ∀ x, r x obj ↔ ((x = a) ∨ (x = b)) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_double (by simp [formula_double, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_double, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_union : Formula := (.or (.mem 0 1) (.mem 0 2))

include ne T in
theorem c_union (a b : X) : ∃ obj, ∀ x, r x obj ↔ ((m x a) ∨ (m x b)) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_union (by simp [formula_union, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_union, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_power : Formula := (.all 2 (.imp (.mem 2 0) (.mem 2 1)))

include ne T in
theorem c_power (a : X) : ∃ obj, ∀ x, r x obj ↔ (Sub m x a) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_power (by simp [formula_power, Formula.firstOnly]) (fun i => if i = 1 then a else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_power, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_succ : Formula := (.or (.mem 0 1) (.eq 0 1))

include ne T in
theorem c_succ (a : X) : ∃ obj, ∀ x, r x obj ↔ ((m x a) ∨ (x = a)) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_succ (by simp [formula_succ, Formula.firstOnly]) (fun i => if i = 1 then a else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_succ, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_omega : Formula := (.all 2 (.imp (.and (.mem 1 2) (.all 3 (.imp (.mem 3 2) (.ex 4 (.and (.all 5 (.iff (.mem 5 4) (.or (.mem 5 3) (.eq 5 3)))) (.mem 4 2)))))) (.mem 0 2)))

include ne T in
theorem c_omega (z : X) : ∃ obj, ∀ x, r x obj ↔ (NatPred m z x) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_omega (by simp [formula_omega, Formula.firstOnly]) (fun i => if i = 1 then z else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_omega, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_goodnat : Formula := (.and (.and (.and (.and (.all 2 (.iff (.mem 2 0) (.mem2 2 0))) (.all 3 (.imp (.mem 3 0) (.all 4 (.iff (.mem 4 3) (.mem2 4 3)))))) (.all 5 (.all 6 (.imp (.mem 5 6) (.imp (.mem 6 0) (.mem 5 0)))))) (.neg (.mem 0 0))) (.all 7 (.imp (.mem 7 0) (.all 8 (.imp (.and (.mem 1 8) (.all 9 (.imp (.mem 9 8) (.ex 10 (.and (.all 11 (.iff (.mem 11 10) (.or (.mem 11 9) (.eq 11 9)))) (.mem 10 8)))))) (.mem 7 8))))))

include ne T in
theorem i_goodnat (z : X) (hz : Zero m z) (h0 : (fun x : X => (((((Uniform m r x) ∧ (∀ y, ((m y x) → (Uniform m r y)))) ∧ (Trans m x)) ∧ (¬ (m x x))) ∧ (∀ y, ((m y x) → (NatPred m z y))))) z)
    (hs : ∀ n s, NatPred m z n → Succ m n s → (fun x : X => (((((Uniform m r x) ∧ (∀ y, ((m y x) → (Uniform m r y)))) ∧ (Trans m x)) ∧ (¬ (m x x))) ∧ (∀ y, ((m y x) → (NatPred m z y))))) n → (fun x : X => (((((Uniform m r x) ∧ (∀ y, ((m y x) → (Uniform m r y)))) ∧ (Trans m x)) ∧ (¬ (m x x))) ∧ (∀ y, ((m y x) → (NatPred m z y))))) s) :
    ∀ n, NatPred m z n → (fun x : X => (((((Uniform m r x) ∧ (∀ y, ((m y x) → (Uniform m r y)))) ∧ (Trans m x)) ∧ (¬ (m x x))) ∧ (∀ y, ((m y x) → (NatPred m z y))))) n := by
  classical
  let v : Nat → X := fun i => if i = 1 then z else Classical.choice (inferInstance : Nonempty X)
  have he (x : X) : formula_goodnat.eval m r (upd v 0 x) ↔ (fun x : X => (((((Uniform m r x) ∧ (∀ y, ((m y x) → (Uniform m r y)))) ∧ (Trans m x)) ∧ (¬ (m x x))) ∧ (∀ y, ((m y x) → (NatPred m z y))))) x := by
    simp [formula_goodnat, v, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc]
  exact fun n hn => (he n).mp (T.induction5 formula_goodnat v z hz ((he z).mpr h0)
    (fun n s hn hsucc hp => (he s).mpr (hs n s hn hsucc ((he n).mp hp))) n hn)

def formula_russell : Formula := (.and (.mem 0 1) (.neg (.mem 0 0)))

include ne T in
theorem c_russell (a : X) : ∃ obj, ∀ x, r x obj ↔ ((m x a) ∧ (¬ (m x x))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_russell (by simp [formula_russell, Formula.firstOnly]) (fun i => if i = 1 then a else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_russell, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_product : Formula := (.ex 3 (.ex 4 (.and (.and (.mem 3 1) (.mem 4 2)) (.ex 5 (.ex 6 (.and (.and (.all 7 (.iff (.mem 7 5) (.or (.eq 7 3) (.eq 7 3)))) (.all 8 (.iff (.mem 8 6) (.or (.eq 8 3) (.eq 8 4))))) (.all 9 (.iff (.mem 9 0) (.or (.eq 9 5) (.eq 9 6))))))))))

include ne T in
theorem c_product (a b : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, (((m i a) ∧ (m j b)) ∧ (Pair m x i j)))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_product (by simp [formula_product, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_product, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_exponential : Formula := (.and (.and (.all 3 (.imp (.mem 3 0) (.ex 4 (.ex 5 (.and (.and (.mem 4 1) (.mem 5 2)) (.ex 6 (.ex 7 (.and (.and (.all 8 (.iff (.mem 8 6) (.or (.eq 8 4) (.eq 8 4)))) (.all 9 (.iff (.mem 9 7) (.or (.eq 9 4) (.eq 9 5))))) (.all 10 (.iff (.mem 10 3) (.or (.eq 10 6) (.eq 10 7)))))))))))) (.all 11 (.imp (.mem 11 1) (.ex 12 (.and (.mem 12 2) (.ex 13 (.and (.mem 13 0) (.ex 14 (.ex 15 (.and (.and (.all 16 (.iff (.mem 16 14) (.or (.eq 16 11) (.eq 16 11)))) (.all 17 (.iff (.mem 17 15) (.or (.eq 17 11) (.eq 17 12))))) (.all 18 (.iff (.mem 18 13) (.or (.eq 18 14) (.eq 18 15)))))))))))))) (.all 19 (.all 20 (.all 21 (.imp (.ex 22 (.and (.mem 22 0) (.ex 23 (.ex 24 (.and (.and (.all 25 (.iff (.mem 25 23) (.or (.eq 25 19) (.eq 25 19)))) (.all 26 (.iff (.mem 26 24) (.or (.eq 26 19) (.eq 26 20))))) (.all 27 (.iff (.mem 27 22) (.or (.eq 27 23) (.eq 27 24))))))))) (.imp (.ex 28 (.and (.mem 28 0) (.ex 29 (.ex 30 (.and (.and (.all 31 (.iff (.mem 31 29) (.or (.eq 31 19) (.eq 31 19)))) (.all 32 (.iff (.mem 32 30) (.or (.eq 32 19) (.eq 32 21))))) (.all 33 (.iff (.mem 33 28) (.or (.eq 33 29) (.eq 33 30))))))))) (.eq 20 21)))))))

include ne T in
theorem c_exponential (a b : X) : ∃ obj, ∀ x, r x obj ↔ (Map m a b x) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_exponential (by simp [formula_exponential, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_exponential, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_identity : Formula := (.ex 2 (.ex 3 (.and (.and (.and (.mem 2 1) (.mem 3 1)) (.ex 4 (.ex 5 (.and (.and (.all 6 (.iff (.mem 6 4) (.or (.eq 6 2) (.eq 6 2)))) (.all 7 (.iff (.mem 7 5) (.or (.eq 7 2) (.eq 7 3))))) (.all 8 (.iff (.mem 8 0) (.or (.eq 8 4) (.eq 8 5)))))))) (.eq 2 3))))

include ne T in
theorem c_identity (a : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i a) ∧ (m j a)) ∧ (Pair m x i j)) ∧ (i = j)))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_identity (by simp [formula_identity, Formula.firstOnly]) (fun i => if i = 1 then a else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_identity, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_constant : Formula := (.ex 4 (.ex 5 (.and (.and (.and (.mem 4 1) (.mem 5 2)) (.ex 6 (.ex 7 (.and (.and (.all 8 (.iff (.mem 8 6) (.or (.eq 8 4) (.eq 8 4)))) (.all 9 (.iff (.mem 9 7) (.or (.eq 9 4) (.eq 9 5))))) (.all 10 (.iff (.mem 10 0) (.or (.eq 10 6) (.eq 10 7)))))))) (.eq 5 3))))

include ne T in
theorem c_constant (a b c : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i a) ∧ (m j b)) ∧ (Pair m x i j)) ∧ (j = c)))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_constant (by simp [formula_constant, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else if i = 3 then c else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_constant, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_compose : Formula := (.ex 6 (.ex 7 (.and (.and (.and (.mem 6 1) (.mem 7 3)) (.ex 8 (.ex 9 (.and (.and (.all 10 (.iff (.mem 10 8) (.or (.eq 10 6) (.eq 10 6)))) (.all 11 (.iff (.mem 11 9) (.or (.eq 11 6) (.eq 11 7))))) (.all 12 (.iff (.mem 12 0) (.or (.eq 12 8) (.eq 12 9)))))))) (.ex 13 (.and (.and (.mem 13 2) (.ex 14 (.and (.mem 14 4) (.ex 15 (.ex 16 (.and (.and (.all 17 (.iff (.mem 17 15) (.or (.eq 17 6) (.eq 17 6)))) (.all 18 (.iff (.mem 18 16) (.or (.eq 18 6) (.eq 18 13))))) (.all 19 (.iff (.mem 19 14) (.or (.eq 19 15) (.eq 19 16)))))))))) (.ex 20 (.and (.mem 20 5) (.ex 21 (.ex 22 (.and (.and (.all 23 (.iff (.mem 23 21) (.or (.eq 23 13) (.eq 23 13)))) (.all 24 (.iff (.mem 24 22) (.or (.eq 24 13) (.eq 24 7))))) (.all 25 (.iff (.mem 25 20) (.or (.eq 25 21) (.eq 25 22))))))))))))))

include ne T in
theorem c_compose (a b c f g : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i a) ∧ (m j c)) ∧ (Pair m x i j)) ∧ (∃ k, (((m k b) ∧ (Edge m f i k)) ∧ (Edge m g k j)))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_compose (by simp [formula_compose, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else if i = 3 then c else if i = 4 then f else if i = 5 then g else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_compose, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_fst : Formula := (.ex 4 (.ex 5 (.and (.and (.and (.mem 4 3) (.mem 5 1)) (.ex 6 (.ex 7 (.and (.and (.all 8 (.iff (.mem 8 6) (.or (.eq 8 4) (.eq 8 4)))) (.all 9 (.iff (.mem 9 7) (.or (.eq 9 4) (.eq 9 5))))) (.all 10 (.iff (.mem 10 0) (.or (.eq 10 6) (.eq 10 7)))))))) (.ex 11 (.and (.mem 11 2) (.ex 12 (.ex 13 (.and (.and (.all 14 (.iff (.mem 14 12) (.or (.eq 14 5) (.eq 14 5)))) (.all 15 (.iff (.mem 15 13) (.or (.eq 15 5) (.eq 15 11))))) (.all 16 (.iff (.mem 16 4) (.or (.eq 16 12) (.eq 16 13))))))))))))

include ne T in
theorem c_fst (a b c : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i c) ∧ (m j a)) ∧ (Pair m x i j)) ∧ (∃ k, ((m k b) ∧ (Pair m i j k)))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_fst (by simp [formula_fst, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else if i = 3 then c else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_fst, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_snd : Formula := (.ex 4 (.ex 5 (.and (.and (.and (.mem 4 3) (.mem 5 2)) (.ex 6 (.ex 7 (.and (.and (.all 8 (.iff (.mem 8 6) (.or (.eq 8 4) (.eq 8 4)))) (.all 9 (.iff (.mem 9 7) (.or (.eq 9 4) (.eq 9 5))))) (.all 10 (.iff (.mem 10 0) (.or (.eq 10 6) (.eq 10 7)))))))) (.ex 11 (.and (.mem 11 1) (.ex 12 (.ex 13 (.and (.and (.all 14 (.iff (.mem 14 12) (.or (.eq 14 11) (.eq 14 11)))) (.all 15 (.iff (.mem 15 13) (.or (.eq 15 11) (.eq 15 5))))) (.all 16 (.iff (.mem 16 4) (.or (.eq 16 12) (.eq 16 13))))))))))))

include ne T in
theorem c_snd (a b c : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i c) ∧ (m j b)) ∧ (Pair m x i j)) ∧ (∃ k, ((m k a) ∧ (Pair m i k j)))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_snd (by simp [formula_snd, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else if i = 3 then c else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_snd, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_pairing : Formula := (.ex 5 (.ex 6 (.and (.and (.and (.mem 5 1) (.mem 6 2)) (.ex 7 (.ex 8 (.and (.and (.all 9 (.iff (.mem 9 7) (.or (.eq 9 5) (.eq 9 5)))) (.all 10 (.iff (.mem 10 8) (.or (.eq 10 5) (.eq 10 6))))) (.all 11 (.iff (.mem 11 0) (.or (.eq 11 7) (.eq 11 8)))))))) (.ex 12 (.ex 13 (.and (.and (.ex 14 (.and (.mem 14 3) (.ex 15 (.ex 16 (.and (.and (.all 17 (.iff (.mem 17 15) (.or (.eq 17 5) (.eq 17 5)))) (.all 18 (.iff (.mem 18 16) (.or (.eq 18 5) (.eq 18 12))))) (.all 19 (.iff (.mem 19 14) (.or (.eq 19 15) (.eq 19 16))))))))) (.ex 20 (.and (.mem 20 4) (.ex 21 (.ex 22 (.and (.and (.all 23 (.iff (.mem 23 21) (.or (.eq 23 5) (.eq 23 5)))) (.all 24 (.iff (.mem 24 22) (.or (.eq 24 5) (.eq 24 13))))) (.all 25 (.iff (.mem 25 20) (.or (.eq 25 21) (.eq 25 22)))))))))) (.ex 26 (.ex 27 (.and (.and (.all 28 (.iff (.mem 28 26) (.or (.eq 28 12) (.eq 28 12)))) (.all 29 (.iff (.mem 29 27) (.or (.eq 29 12) (.eq 29 13))))) (.all 30 (.iff (.mem 30 6) (.or (.eq 30 26) (.eq 30 27)))))))))))))

include ne T in
theorem c_pairing (d c f g : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i d) ∧ (m j c)) ∧ (Pair m x i j)) ∧ (∃ u, (∃ v, (((Edge m f i u) ∧ (Edge m g i v)) ∧ (Pair m j u v))))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_pairing (by simp [formula_pairing, Formula.firstOnly]) (fun i => if i = 1 then d else if i = 2 then c else if i = 3 then f else if i = 4 then g else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_pairing, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_equalizer : Formula := (.and (.mem 0 1) (.ex 4 (.and (.ex 5 (.and (.mem 5 2) (.ex 6 (.ex 7 (.and (.and (.all 8 (.iff (.mem 8 6) (.or (.eq 8 0) (.eq 8 0)))) (.all 9 (.iff (.mem 9 7) (.or (.eq 9 0) (.eq 9 4))))) (.all 10 (.iff (.mem 10 5) (.or (.eq 10 6) (.eq 10 7))))))))) (.ex 11 (.and (.mem 11 3) (.ex 12 (.ex 13 (.and (.and (.all 14 (.iff (.mem 14 12) (.or (.eq 14 0) (.eq 14 0)))) (.all 15 (.iff (.mem 15 13) (.or (.eq 15 0) (.eq 15 4))))) (.all 16 (.iff (.mem 16 11) (.or (.eq 16 12) (.eq 16 13))))))))))))

include ne T in
theorem c_equalizer (a f g : X) : ∃ obj, ∀ x, r x obj ↔ ((m x a) ∧ (∃ y, ((Edge m f x y) ∧ (Edge m g x y)))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_equalizer (by simp [formula_equalizer, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then f else if i = 3 then g else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_equalizer, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_inclusion : Formula := (.ex 3 (.ex 4 (.and (.and (.and (.mem 3 1) (.mem 4 2)) (.ex 5 (.ex 6 (.and (.and (.all 7 (.iff (.mem 7 5) (.or (.eq 7 3) (.eq 7 3)))) (.all 8 (.iff (.mem 8 6) (.or (.eq 8 3) (.eq 8 4))))) (.all 9 (.iff (.mem 9 0) (.or (.eq 9 5) (.eq 9 6)))))))) (.eq 3 4))))

include ne T in
theorem c_inclusion (a b : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i a) ∧ (m j b)) ∧ (Pair m x i j)) ∧ (i = j)))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_inclusion (by simp [formula_inclusion, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_inclusion, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_eval : Formula := (.ex 3 (.ex 4 (.and (.and (.and (.mem 3 1) (.mem 4 2)) (.ex 5 (.ex 6 (.and (.and (.all 7 (.iff (.mem 7 5) (.or (.eq 7 3) (.eq 7 3)))) (.all 8 (.iff (.mem 8 6) (.or (.eq 8 3) (.eq 8 4))))) (.all 9 (.iff (.mem 9 0) (.or (.eq 9 5) (.eq 9 6)))))))) (.ex 10 (.ex 11 (.and (.ex 12 (.ex 13 (.and (.and (.all 14 (.iff (.mem 14 12) (.or (.eq 14 10) (.eq 14 10)))) (.all 15 (.iff (.mem 15 13) (.or (.eq 15 10) (.eq 15 11))))) (.all 16 (.iff (.mem 16 3) (.or (.eq 16 12) (.eq 16 13))))))) (.ex 17 (.and (.mem 17 10) (.ex 18 (.ex 19 (.and (.and (.all 20 (.iff (.mem 20 18) (.or (.eq 20 11) (.eq 20 11)))) (.all 21 (.iff (.mem 21 19) (.or (.eq 21 11) (.eq 21 4))))) (.all 22 (.iff (.mem 22 17) (.or (.eq 22 18) (.eq 22 19)))))))))))))))

include ne T in
theorem c_eval (c b : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i c) ∧ (m j b)) ∧ (Pair m x i j)) ∧ (∃ k, (∃ v, ((Pair m i k v) ∧ (Edge m k v j))))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_eval (by simp [formula_eval, Formula.firstOnly]) (fun i => if i = 1 then c else if i = 2 then b else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_eval, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_section : Formula := (.ex 5 (.ex 6 (.and (.and (.and (.mem 5 1) (.mem 6 2)) (.ex 7 (.ex 8 (.and (.and (.all 9 (.iff (.mem 9 7) (.or (.eq 9 5) (.eq 9 5)))) (.all 10 (.iff (.mem 10 8) (.or (.eq 10 5) (.eq 10 6))))) (.all 11 (.iff (.mem 11 0) (.or (.eq 11 7) (.eq 11 8)))))))) (.ex 12 (.and (.ex 13 (.ex 14 (.and (.and (.all 15 (.iff (.mem 15 13) (.or (.eq 15 4) (.eq 15 4)))) (.all 16 (.iff (.mem 16 14) (.or (.eq 16 4) (.eq 16 5))))) (.all 17 (.iff (.mem 17 12) (.or (.eq 17 13) (.eq 17 14))))))) (.ex 18 (.and (.mem 18 3) (.ex 19 (.ex 20 (.and (.and (.all 21 (.iff (.mem 21 19) (.or (.eq 21 12) (.eq 21 12)))) (.all 22 (.iff (.mem 22 20) (.or (.eq 22 12) (.eq 22 6))))) (.all 23 (.iff (.mem 23 18) (.or (.eq 23 19) (.eq 23 20))))))))))))))

include ne T in
theorem c_section (a b h t : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i a) ∧ (m j b)) ∧ (Pair m x i j)) ∧ (∃ p, ((Pair m p t i) ∧ (Edge m h p j)))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_section (by simp [formula_section, Formula.firstOnly]) (fun i => if i = 1 then a else if i = 2 then b else if i = 3 then h else if i = 4 then t else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_section, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_curry : Formula := (.ex 5 (.ex 6 (.and (.and (.and (.mem 5 1) (.mem 6 2)) (.ex 7 (.ex 8 (.and (.and (.all 9 (.iff (.mem 9 7) (.or (.eq 9 5) (.eq 9 5)))) (.all 10 (.iff (.mem 10 8) (.or (.eq 10 5) (.eq 10 6))))) (.all 11 (.iff (.mem 11 0) (.or (.eq 11 7) (.eq 11 8)))))))) (.all 12 (.all 13 (.imp (.mem 12 3) (.iff (.ex 14 (.and (.mem 14 6) (.ex 15 (.ex 16 (.and (.and (.all 17 (.iff (.mem 17 15) (.or (.eq 17 12) (.eq 17 12)))) (.all 18 (.iff (.mem 18 16) (.or (.eq 18 12) (.eq 18 13))))) (.all 19 (.iff (.mem 19 14) (.or (.eq 19 15) (.eq 19 16))))))))) (.ex 20 (.and (.ex 21 (.ex 22 (.and (.and (.all 23 (.iff (.mem 23 21) (.or (.eq 23 5) (.eq 23 5)))) (.all 24 (.iff (.mem 24 22) (.or (.eq 24 5) (.eq 24 12))))) (.all 25 (.iff (.mem 25 20) (.or (.eq 25 21) (.eq 25 22))))))) (.ex 26 (.and (.mem 26 4) (.ex 27 (.ex 28 (.and (.and (.all 29 (.iff (.mem 29 27) (.or (.eq 29 20) (.eq 29 20)))) (.all 30 (.iff (.mem 30 28) (.or (.eq 30 20) (.eq 30 13))))) (.all 31 (.iff (.mem 31 26) (.or (.eq 31 27) (.eq 31 28))))))))))))))))))

include ne T in
theorem c_curry (d e a h : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i d) ∧ (m j e)) ∧ (Pair m x i j)) ∧ (∀ u, (∀ v, ((m u a) → ((Edge m j u v) ↔ (∃ p, ((Pair m p i u) ∧ (Edge m h p v)))))))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_curry (by simp [formula_curry, Formula.firstOnly]) (fun i => if i = 1 then d else if i = 2 then e else if i = 3 then a else if i = 4 then h else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_curry, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_char : Formula := (.ex 6 (.ex 7 (.and (.and (.and (.mem 6 1) (.mem 7 2)) (.ex 8 (.ex 9 (.and (.and (.all 10 (.iff (.mem 10 8) (.or (.eq 10 6) (.eq 10 6)))) (.all 11 (.iff (.mem 11 9) (.or (.eq 11 6) (.eq 11 7))))) (.all 12 (.iff (.mem 12 0) (.or (.eq 12 8) (.eq 12 9)))))))) (.or (.and (.ex 13 (.ex 14 (.and (.mem 14 3) (.ex 15 (.ex 16 (.and (.and (.all 17 (.iff (.mem 17 15) (.or (.eq 17 13) (.eq 17 13)))) (.all 18 (.iff (.mem 18 16) (.or (.eq 18 13) (.eq 18 6))))) (.all 19 (.iff (.mem 19 14) (.or (.eq 19 15) (.eq 19 16)))))))))) (.eq 7 5)) (.and (.neg (.ex 20 (.ex 21 (.and (.mem 21 3) (.ex 22 (.ex 23 (.and (.and (.all 24 (.iff (.mem 24 22) (.or (.eq 24 20) (.eq 24 20)))) (.all 25 (.iff (.mem 25 23) (.or (.eq 25 20) (.eq 25 6))))) (.all 26 (.iff (.mem 26 21) (.or (.eq 26 22) (.eq 26 23))))))))))) (.eq 7 4))))))

include ne T in
theorem c_char (b two i0 z o : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i b) ∧ (m j two)) ∧ (Pair m x i j)) ∧ (((∃ k, (Edge m i0 k i)) ∧ (j = o)) ∨ ((¬ (∃ k, (Edge m i0 k i))) ∧ (j = z)))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_char (by simp [formula_char, Formula.firstOnly]) (fun i => if i = 1 then b else if i = 2 then two else if i = 3 then i0 else if i = 4 then z else if i = 5 then o else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_char, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_factor : Formula := (.ex 5 (.ex 6 (.and (.and (.and (.mem 5 1) (.mem 6 2)) (.ex 7 (.ex 8 (.and (.and (.all 9 (.iff (.mem 9 7) (.or (.eq 9 5) (.eq 9 5)))) (.all 10 (.iff (.mem 10 8) (.or (.eq 10 5) (.eq 10 6))))) (.all 11 (.iff (.mem 11 0) (.or (.eq 11 7) (.eq 11 8)))))))) (.ex 12 (.and (.ex 13 (.and (.mem 13 3) (.ex 14 (.ex 15 (.and (.and (.all 16 (.iff (.mem 16 14) (.or (.eq 16 5) (.eq 16 5)))) (.all 17 (.iff (.mem 17 15) (.or (.eq 17 5) (.eq 17 12))))) (.all 18 (.iff (.mem 18 13) (.or (.eq 18 14) (.eq 18 15))))))))) (.ex 19 (.and (.mem 19 4) (.ex 20 (.ex 21 (.and (.and (.all 22 (.iff (.mem 22 20) (.or (.eq 22 6) (.eq 22 6)))) (.all 23 (.iff (.mem 23 21) (.or (.eq 23 6) (.eq 23 12))))) (.all 24 (.iff (.mem 24 19) (.or (.eq 24 20) (.eq 24 21))))))))))))))

include ne T in
theorem c_factor (d a h i0 : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i d) ∧ (m j a)) ∧ (Pair m x i j)) ∧ (∃ y, ((Edge m h i y) ∧ (Edge m i0 j y)))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_factor (by simp [formula_factor, Formula.firstOnly]) (fun i => if i = 1 then d else if i = 2 then a else if i = 3 then h else if i = 4 then i0 else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_factor, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_successor : Formula := (.ex 2 (.ex 3 (.and (.and (.and (.mem 2 1) (.mem 3 1)) (.ex 4 (.ex 5 (.and (.and (.all 6 (.iff (.mem 6 4) (.or (.eq 6 2) (.eq 6 2)))) (.all 7 (.iff (.mem 7 5) (.or (.eq 7 2) (.eq 7 3))))) (.all 8 (.iff (.mem 8 0) (.or (.eq 8 4) (.eq 8 5)))))))) (.all 9 (.iff (.mem 9 3) (.or (.mem 9 2) (.eq 9 2)))))))

include ne T in
theorem c_successor (w : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i w) ∧ (m j w)) ∧ (Pair m x i j)) ∧ (Succ m i j)))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_successor (by simp [formula_successor, Formula.firstOnly]) (fun i => if i = 1 then w else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_successor, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_least : Formula := (.ex 6 (.ex 7 (.and (.and (.and (.mem 6 1) (.mem 7 2)) (.ex 8 (.ex 9 (.and (.and (.all 10 (.iff (.mem 10 8) (.or (.eq 10 6) (.eq 10 6)))) (.all 11 (.iff (.mem 11 9) (.or (.eq 11 6) (.eq 11 7))))) (.all 12 (.iff (.mem 12 0) (.or (.eq 12 8) (.eq 12 9)))))))) (.all 13 (.imp (.and (.ex 14 (.and (.mem 14 13) (.ex 15 (.ex 16 (.and (.and (.all 17 (.iff (.mem 17 15) (.or (.eq 17 3) (.eq 17 3)))) (.all 18 (.iff (.mem 18 16) (.or (.eq 18 3) (.eq 18 4))))) (.all 19 (.iff (.mem 19 14) (.or (.eq 19 15) (.eq 19 16))))))))) (.all 20 (.all 21 (.all 22 (.all 23 (.imp (.mem 20 1) (.imp (.mem 21 1) (.imp (.mem 22 2) (.imp (.mem 23 2) (.imp (.all 24 (.iff (.mem 24 21) (.or (.mem 24 20) (.eq 24 20)))) (.imp (.ex 25 (.and (.mem 25 13) (.ex 26 (.ex 27 (.and (.and (.all 28 (.iff (.mem 28 26) (.or (.eq 28 20) (.eq 28 20)))) (.all 29 (.iff (.mem 29 27) (.or (.eq 29 20) (.eq 29 22))))) (.all 30 (.iff (.mem 30 25) (.or (.eq 30 26) (.eq 30 27))))))))) (.imp (.ex 31 (.and (.mem 31 5) (.ex 32 (.ex 33 (.and (.and (.all 34 (.iff (.mem 34 32) (.or (.eq 34 22) (.eq 34 22)))) (.all 35 (.iff (.mem 35 33) (.or (.eq 35 22) (.eq 35 23))))) (.all 36 (.iff (.mem 36 31) (.or (.eq 36 32) (.eq 36 33))))))))) (.ex 37 (.and (.mem 37 13) (.ex 38 (.ex 39 (.and (.and (.all 40 (.iff (.mem 40 38) (.or (.eq 40 21) (.eq 40 21)))) (.all 41 (.iff (.mem 41 39) (.or (.eq 41 21) (.eq 41 23))))) (.all 42 (.iff (.mem 42 37) (.or (.eq 42 38) (.eq 42 39))))))))))))))))))))) (.ex 43 (.and (.mem 43 13) (.ex 44 (.ex 45 (.and (.and (.all 46 (.iff (.mem 46 44) (.or (.eq 46 6) (.eq 46 6)))) (.all 47 (.iff (.mem 47 45) (.or (.eq 47 6) (.eq 47 7))))) (.all 48 (.iff (.mem 48 43) (.or (.eq 48 44) (.eq 48 45))))))))))))))

include ne T in
theorem c_least (w a z b f : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i w) ∧ (m j a)) ∧ (Pair m x i j)) ∧ (LeastRel m w a z b f i j)))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_least (by simp [formula_least, Formula.firstOnly]) (fun i => if i = 1 then w else if i = 2 then a else if i = 3 then z else if i = 4 then b else if i = 5 then f else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_least, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_generated : Formula := (.ex 7 (.ex 8 (.and (.and (.and (.mem 7 1) (.mem 8 2)) (.ex 9 (.ex 10 (.and (.and (.all 11 (.iff (.mem 11 9) (.or (.eq 11 7) (.eq 11 7)))) (.all 12 (.iff (.mem 12 10) (.or (.eq 12 7) (.eq 12 8))))) (.all 13 (.iff (.mem 13 0) (.or (.eq 13 9) (.eq 13 10)))))))) (.or (.and (.eq 7 3) (.eq 8 4)) (.ex 14 (.ex 15 (.and (.and (.and (.and (.mem 14 1) (.mem 15 2)) (.all 16 (.iff (.mem 16 7) (.or (.mem 16 14) (.eq 16 14))))) (.ex 17 (.and (.mem 17 6) (.ex 18 (.ex 19 (.and (.and (.all 20 (.iff (.mem 20 18) (.or (.eq 20 14) (.eq 20 14)))) (.all 21 (.iff (.mem 21 19) (.or (.eq 21 14) (.eq 21 15))))) (.all 22 (.iff (.mem 22 17) (.or (.eq 22 18) (.eq 22 19)))))))))) (.ex 23 (.and (.mem 23 5) (.ex 24 (.ex 25 (.and (.and (.all 26 (.iff (.mem 26 24) (.or (.eq 26 15) (.eq 26 15)))) (.all 27 (.iff (.mem 27 25) (.or (.eq 27 15) (.eq 27 8))))) (.all 28 (.iff (.mem 28 23) (.or (.eq 28 24) (.eq 28 25))))))))))))))))

include ne T in
theorem c_generated (w a z b f g : X) : ∃ obj, ∀ x, r x obj ↔ (∃ i, (∃ j, ((((m i w) ∧ (m j a)) ∧ (Pair m x i j)) ∧ (((i = z) ∧ (j = b)) ∨ (∃ k, (∃ y, (((((m k w) ∧ (m y a)) ∧ (Succ m k i)) ∧ (Edge m g k y)) ∧ (Edge m f y j)))))))) := by
  classical
  obtain ⟨obj, ha⟩ := T.comp formula_generated (by simp [formula_generated, Formula.firstOnly]) (fun i => if i = 1 then w else if i = 2 then a else if i = 3 then z else if i = 4 then b else if i = 5 then f else if i = 6 then g else Classical.choice (inferInstance : Nonempty X))
  exact ⟨obj, by simpa [formula_generated, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc] using ha⟩

def formula_recursion : Formula := (.ex 5 (.and (.and (.mem 5 3) (.ex 6 (.and (.mem 6 4) (.ex 7 (.ex 8 (.and (.and (.all 9 (.iff (.mem 9 7) (.or (.eq 9 0) (.eq 9 0)))) (.all 10 (.iff (.mem 10 8) (.or (.eq 10 0) (.eq 10 5))))) (.all 11 (.iff (.mem 11 6) (.or (.eq 11 7) (.eq 11 8)))))))))) (.all 12 (.imp (.ex 13 (.and (.mem 13 4) (.ex 14 (.ex 15 (.and (.and (.all 16 (.iff (.mem 16 14) (.or (.eq 16 0) (.eq 16 0)))) (.all 17 (.iff (.mem 17 15) (.or (.eq 17 0) (.eq 17 12))))) (.all 18 (.iff (.mem 18 13) (.or (.eq 18 14) (.eq 18 15))))))))) (.eq 12 5)))))

include ne T in
theorem i_recursion (z w a g : X) (hz : Zero m z) (h0 : (fun x : X => (∃ y, (((m y a) ∧ (Edge m g x y)) ∧ (∀ v, ((Edge m g x v) → (v = y)))))) z)
    (hs : ∀ n s, NatPred m z n → Succ m n s → (fun x : X => (∃ y, (((m y a) ∧ (Edge m g x y)) ∧ (∀ v, ((Edge m g x v) → (v = y)))))) n → (fun x : X => (∃ y, (((m y a) ∧ (Edge m g x y)) ∧ (∀ v, ((Edge m g x v) → (v = y)))))) s) :
    ∀ n, NatPred m z n → (fun x : X => (∃ y, (((m y a) ∧ (Edge m g x y)) ∧ (∀ v, ((Edge m g x v) → (v = y)))))) n := by
  classical
  let v : Nat → X := fun i => if i = 1 then z else if i = 2 then w else if i = 3 then a else if i = 4 then g else Classical.choice (inferInstance : Nonempty X)
  have he (x : X) : formula_recursion.eval m r (upd v 0 x) ↔ (fun x : X => (∃ y, (((m y a) ∧ (Edge m g x y)) ∧ (∀ v, ((Edge m g x v) → (v = y)))))) x := by
    simp [formula_recursion, v, Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc]
  exact fun n hn => (he n).mp (T.induction5 formula_recursion v z hz ((he z).mpr h0)
    (fun n s hn hsucc hp => (he s).mpr (hs n s hn hsucc ((he n).mp hp))) n hn)

end DESTHU

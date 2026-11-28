import DESTHU.Instances

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHU
universe u
variable {X : Type u} [ne : Nonempty X] {m r : X → X → Prop} (T : Core m r)

include ne T in
theorem realize {P : X → Prop} {a : X} (ha : ∀ x, r x a ↔ P x)
    (hp : ∀ x, P x → Uniform m r x) : Uniform m r a ∧ ∀ x, m x a ↔ P x := by
  have hu := T.uc2 a (fun x hx => hp x ((ha x).mp hx))
  exact ⟨hu, fun x => (hu x).trans (ha x)⟩

include ne T in
theorem uniform_of_members {a : X} (ha : ∀ x, m x a → Uniform m r x) : Uniform m r a := by
  obtain ⟨b, hb⟩ := c_copy T a
  obtain ⟨hu, he⟩ := realize T hb ha
  have e : b = a := T.ext1 b a he
  exact e ▸ hu

theorem hu_mem {a x : X} (ha : HU m r a) (hx : m x a) : HU m r x := by
  obtain ⟨_, t, ht, hu, hs⟩ := ha
  have hxt := hs x hx
  exact ⟨hu x hxt, t, ht, hu, fun y hy => ht y x hy hxt⟩

include ne T in
theorem hu_sub {a b : X} (hb : HU m r b) (hs : Sub m a b) : HU m r a := by
  obtain ⟨_, t, ht, hu, hbt⟩ := hb
  have ha : ∀ x, m x a → Uniform m r x := fun x hx => hu x (hbt x (hs x hx))
  exact ⟨uniform_of_members T ha, t, ht, hu, fun x hx => hbt x (hs x hx)⟩

include ne T in
theorem empty_exists : ∃ z, HU m r z ∧ Zero m z := by
  obtain ⟨z, hz⟩ := c_empty T
  obtain ⟨hu, he⟩ := realize T hz (by intro x h; exact h.elim)
  have h0 : Zero m z := fun x hx => (he x).mp hx
  exact ⟨z, ⟨hu, z, fun _ y _ hy => (h0 y hy).elim, fun x hx => (h0 x hx).elim, fun _ hx => hx⟩, h0⟩

include ne T in
theorem power_of_uniform_members {a : X} (ha : ∀ x, m x a → Uniform m r x) :
    ∃ p, Uniform m r p ∧ Powers m a p := by
  obtain ⟨p, hp⟩ := c_power T a
  exact ⟨p, realize T hp (fun x hx => uniform_of_members T (fun y hy => ha y (hx y hy)))⟩

include ne T in
theorem power_hu {a : X} (ha : HU m r a) : ∃ p, HU m r p ∧ Powers m a p := by
  obtain ⟨p, hpu, hp⟩ := power_of_uniform_members T (fun x hx => (hu_mem ha hx).1)
  obtain ⟨_, t, ht, htu, hat⟩ := ha
  obtain ⟨q, _, hq⟩ := power_of_uniform_members T htu
  have hqt : Trans m q := by
    intro x y hxy hy
    apply (hq x).mpr
    intro s hs
    exact ht s x hs ((hq y).mp hy x hxy)
  have hqu : ∀ x, m x q → Uniform m r x :=
    fun x hx => uniform_of_members T (fun y hy => htu y ((hq x).mp hx y hy))
  exact ⟨p, ⟨hpu, q, hqt, hqu, fun x hx => (hq x).mpr (fun y hy => hat y ((hp x).mp hx y hy))⟩, hp⟩

include ne T in
theorem common_bound {a b : X} (ha : HU m r a) (hb : HU m r b) :
    ∃ t, Trans m t ∧ (∀ x, m x t → Uniform m r x) ∧ Sub m a t ∧ Sub m b t := by
  obtain ⟨_, ta, hta, hua, hsa⟩ := ha
  obtain ⟨_, tb, htb, hub, hsb⟩ := hb
  obtain ⟨t, h⟩ := c_union T ta tb
  obtain ⟨_, he⟩ := realize T h (by intro x hx; rcases hx with hx | hx; exact hua x hx; exact hub x hx)
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hy
    apply (he x).mpr
    rcases (he y).mp hy with hy | hy
    · exact Or.inl (hta x y hxy hy)
    · exact Or.inr (htb x y hxy hy)
  · intro x hx
    rcases (he x).mp hx with hx | hx
    · exact hua x hx
    · exact hub x hx
  · exact fun x hx => (he x).mpr (Or.inl (hsa x hx))
  · exact fun x hx => (he x).mpr (Or.inr (hsb x hx))

include ne T in
theorem double_hu {a b : X} (ha : HU m r a) (hb : HU m r b) : ∃ p, HU m r p ∧ Double m p a b := by
  obtain ⟨t, ht, htu, hsa, hsb⟩ := common_bound T ha hb
  have htH : HU m r t := ⟨uniform_of_members T htu, t, ht, htu, fun _ h => h⟩
  obtain ⟨q, hqH, hq⟩ := power_hu T htH
  obtain ⟨p, hp⟩ := c_double T a b
  obtain ⟨_, he⟩ := realize T hp (by intro x hx; rcases hx with rfl | rfl; exact ha.1; exact hb.1)
  have hsub : Sub m p q := by
    intro x hx
    apply (hq x).mpr
    rcases (he x).mp hx with rfl | rfl
    · exact hsa
    · exact hsb
  exact ⟨p, hu_sub T hqH hsub, he⟩

include ne T in
theorem pair_hu {a b : X} (ha : HU m r a) (hb : HU m r b) : ∃ p, HU m r p ∧ Pair m p a b := by
  obtain ⟨s, hsH, hs⟩ := double_hu T ha ha
  obtain ⟨t, htH, ht⟩ := double_hu T ha hb
  obtain ⟨p, hpH, hp⟩ := double_hu T hsH htH
  exact ⟨p, hpH, s, t, hs, ht, hp⟩

include ne T in
theorem pair_unique {p q a b : X} (hp : Pair m p a b) (hq : Pair m q a b) : p = q := by
  obtain ⟨s,t,hs,ht,hp⟩ := hp
  obtain ⟨s',t',hs',ht',hq⟩ := hq
  have es : s = s' := T.ext1 _ _ (fun x => (hs x).trans (hs' x).symm)
  have et : t = t' := T.ext1 _ _ (fun x => (ht x).trans (ht' x).symm)
  subst s'; subst t'
  exact T.ext1 _ _ (fun x => (hp x).trans (hq x).symm)

include ne T in
theorem pair_coords {p a b c d : X} (h : Pair m p a b) (h' : Pair m p c d) : a = c ∧ b = d := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨s',t',hs',ht',hp'⟩ := h'
  have ca : ∀ k, m k p → m a k := by
    intro k hk
    rcases (hp k).mp hk with rfl | rfl
    · exact (hs a).mpr (Or.inl rfl)
    · exact (ht a).mpr (Or.inl rfl)
  have e : a = c := by
    have h := (hs' a).mp (ca s' ((hp' s').mpr (Or.inl rfl)))
    exact h.elim id id
  subst c
  have hb : ∃ k, m k p ∧ m b k := ⟨t,(hp t).mpr (Or.inr rfl),(ht b).mpr (Or.inr rfl)⟩
  have hd : ∃ k, m k p ∧ m d k := ⟨t',(hp' t').mpr (Or.inr rfl),(ht' d).mpr (Or.inr rfl)⟩
  have hbd : b = a ∨ b = d := by
    obtain ⟨k,hk,hbk⟩ := hb
    rcases (hp' k).mp hk with rfl | rfl
    · exact Or.inl (((hs' b).mp hbk).elim id id)
    · exact (ht' b).mp hbk
  have hdb : d = a ∨ d = b := by
    obtain ⟨k,hk,hdk⟩ := hd
    rcases (hp k).mp hk with rfl | rfl
    · exact Or.inl (((hs d).mp hdk).elim id id)
    · exact (ht d).mp hdk
  refine ⟨rfl, ?_⟩
  rcases hbd with hba | hbd
  · rcases hdb with hda | hdb
    · exact hba.trans hda.symm
    · exact hdb.symm
  · exact hbd

include ne T in
theorem product_hu {a b : X} (ha : HU m r a) (hb : HU m r b) : ∃ c, HU m r c ∧ Product m a b c := by
  obtain ⟨t, ht, htu, hsa, hsb⟩ := common_bound T ha hb
  have htH : HU m r t := ⟨uniform_of_members T htu, t, ht, htu, fun _ h => h⟩
  obtain ⟨p, hpH, hp⟩ := power_hu T htH
  obtain ⟨q, hqH, hq⟩ := power_hu T hpH
  obtain ⟨c, hc⟩ := c_product T a b
  have bound : ∀ k, (∃ x y, (m x a ∧ m y b) ∧ Pair m k x y) → m k q := by
    rintro k ⟨x,y,⟨hx,hy⟩,s,l,hs,hl,hk⟩
    apply (hq k).mpr
    intro v hv
    apply (hp v).mpr
    intro z hz
    rcases (hk v).mp hv with ev | ev
    · subst v
      exact ((hs z).mp hz).elim (fun ez => ez.symm ▸ hsa x hx) (fun ez => ez.symm ▸ hsa x hx)
    · subst v
      exact ((hl z).mp hz).elim (fun ez => ez.symm ▸ hsa x hx) (fun ez => ez.symm ▸ hsb y hy)
  obtain ⟨_, he⟩ := realize T hc (fun x hx => (hu_mem hqH (bound x hx)).1)
  exact ⟨c, hu_sub T hqH (fun x hx => bound x ((he x).mp hx)), by simpa only [Product, and_assoc] using he⟩

include ne T in
theorem exponential_hu {a b : X} (ha : HU m r a) (hb : HU m r b) : ∃ e, HU m r e ∧ Exponential m a b e := by
  obtain ⟨c,hcH,hc⟩ := product_hu T ha hb
  obtain ⟨p,hpH,hp⟩ := power_hu T hcH
  obtain ⟨e,he⟩ := c_exponential T a b
  have bound : ∀ g, Map m a b g → m g p := fun g hg => (hp g).mpr (fun x hx => (hc x).mpr (hg.1 x hx))
  obtain ⟨_,he'⟩ := realize T he (fun g hg => (hu_mem hpH (bound g hg)).1)
  exact ⟨e,hu_sub T hpH (fun g hg => bound g ((he' g).mp hg)),he'⟩

include ne T in
theorem no_internal_HU_set : ¬ ∃ a, ∀ x, m x a ↔ HU m r x := by
  rintro ⟨a,ha⟩
  have hau : ∀ x, m x a → Uniform m r x := fun x hx => ((ha x).mp hx).1
  have htr : Trans m a := fun x y hxy hy => (ha x).mpr (hu_mem ((ha y).mp hy) hxy)
  have hH : HU m r a := ⟨uniform_of_members T hau,a,htr,hau,fun _ h => h⟩
  obtain ⟨b,hb⟩ := c_russell T a
  obtain ⟨_,he⟩ := realize T hb (fun x hx => hau x hx.1)
  have hbH := hu_sub T hH (fun x hx => ((he x).mp hx).1)
  have hba := (ha b).mpr hbH
  have iff := he b
  by_cases h : m b b
  · exact ((iff.mp h).2 h)
  · exact h (iff.mpr ⟨hba,h⟩)

end DESTHU

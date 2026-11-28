import DESTHU.Closure
set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHU
universe u
variable {X : Type u} [ne : Nonempty X] {m r : X → X → Prop} (T : Core m r)

include ne T in
theorem map_bounds {a b g x y : X} (h : Map m a b g) (he : Edge m g x y) : m x a ∧ m y b := by
  obtain ⟨p,hp,hpair⟩ := he
  obtain ⟨u,v,hu,hv,hp'⟩ := h.1 p hp
  obtain ⟨e₁,e₂⟩ := pair_coords T hpair hp'
  exact ⟨e₁.symm ▸ hu,e₂.symm ▸ hv⟩

include ne T in
theorem graph_ext {a b c d g h : X} (hg : Map m a b g) (hh : Map m c d h)
    (he : ∀ x y, Edge m g x y ↔ Edge m h x y) : g = h := by
  apply T.ext1
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,_,_,hpair⟩ := hg.1 p hp
    obtain ⟨q,hq,hq'⟩ := (he x y).mp ⟨p,hp,hpair⟩
    exact pair_unique T hq' hpair ▸ hq
  · intro hp
    obtain ⟨x,y,_,_,hpair⟩ := hh.1 p hp
    obtain ⟨q,hq,hq'⟩ := (he x y).mpr ⟨p,hp,hpair⟩
    exact pair_unique T hq' hpair ▸ hq

include ne T in
theorem graph_eq_of_sub {a b c g h : X} (hg : Map m a b g) (hh : Map m a c h)
    (hs : ∀ x y, Edge m g x y → Edge m h x y) : g = h := by
  apply graph_ext T hg hh
  intro x y
  refine ⟨hs x y, ?_⟩
  intro hy
  obtain ⟨z,_,hz⟩ := hg.2.1 x (map_bounds T hh hy).1
  have e := hh.2.2 x z y (hs x z hz) hy
  exact e ▸ hz

include ne T in
theorem collect_graph {a b : X} (ha : HU m r a) (hb : HU m r b) (R : X → X → Prop)
    (hc : ∃ g, ∀ p, r p g ↔ ∃ x y, ((m x a ∧ m y b) ∧ Pair m p x y) ∧ R x y) :
    ∃ g, HU m r g ∧ (∀ p, m p g → ∃ x y, m x a ∧ m y b ∧ Pair m p x y) ∧ Rep m a b g R := by
  obtain ⟨c,hcH,hc'⟩ := product_hu T ha hb
  obtain ⟨g,hg⟩ := hc
  have bd : ∀ p, (∃ x y, ((m x a ∧ m y b) ∧ Pair m p x y) ∧ R x y) → m p c := by
    rintro p ⟨x,y,⟨⟨hx,hy⟩,hp⟩,_⟩
    exact (hc' p).mpr ⟨x,y,hx,hy,hp⟩
  obtain ⟨_,he⟩ := realize T hg (fun p hp => (hu_mem hcH (bd p hp)).1)
  refine ⟨g,hu_sub T hcH (fun p hp => bd p ((he p).mp hp)),?_,?_⟩
  · intro p hp
    exact (hc' p).mp (bd p ((he p).mp hp))
  · intro x y
    constructor
    · rintro ⟨p,hp,hpair⟩
      obtain ⟨u,v,⟨⟨hu,hv⟩,hp'⟩,hr⟩ := (he p).mp hp
      obtain ⟨e₁,e₂⟩ := pair_coords T hpair hp'
      subst u; subst v
      exact ⟨hu,hv,hr⟩
    · rintro ⟨hx,hy,hr⟩
      obtain ⟨p,_,hp⟩ := pair_hu T (hu_mem ha hx) (hu_mem hb hy)
      exact ⟨p,(he p).mpr ⟨x,y,⟨⟨hx,hy⟩,hp⟩,hr⟩,hp⟩

include ne T in
theorem make_map {a b : X} (ha : HU m r a) (hb : HU m r b) (R : X → X → Prop)
    (hc : ∃ g, ∀ p, r p g ↔ ∃ x y, ((m x a ∧ m y b) ∧ Pair m p x y) ∧ R x y)
    (ht : ∀ x, m x a → ∃ y, m y b ∧ R x y)
    (hf : ∀ x y z, m x a → m y b → m z b → R x y → R x z → y = z) :
    ∃! g, Hom m r a b g ∧ Rep m a b g R := by
  obtain ⟨g,hg,hv,he⟩ := collect_graph T ha hb R hc
  have hm : Map m a b g := ⟨hv, (by
    intro x hx
    obtain ⟨y,hy,hr⟩ := ht x hx
    exact ⟨y,hy,(he x y).mpr ⟨hx,hy,hr⟩⟩), (by
    intro x y z hy hz
    obtain ⟨hx,hy',hry⟩ := (he x y).mp hy
    obtain ⟨_,hz',hrz⟩ := (he x z).mp hz
    exact hf x y z hx hy' hz' hry hrz)⟩
  refine ⟨g,⟨⟨hg,hm⟩,he⟩,?_⟩
  intro q hq
  exact graph_ext T hq.1.2 hm (fun x y => (hq.2 x y).trans (he x y).symm)

include ne T in
theorem constant_map {a b c : X} (ha : HU m r a) (hb : HU m r b) (hc : m c b) :
    ∃! g, Hom m r a b g ∧ Rep m a b g (fun _ y => y = c) := by
  apply make_map T ha hb _ (c_constant T a b c)
  · exact fun _ _ => ⟨c,hc,rfl⟩
  · intro x y z _ _ _ hy hz
    exact hy.trans hz.symm

include ne T in
theorem category_exists : CategorySpec m r := by
  constructor
  · intro a ha
    apply make_map T ha ha _ (c_identity T a)
    · exact fun x hx => ⟨x,hx,rfl⟩
    · intro x y z _ _ _ hy hz; exact hy.symm.trans hz
  · intro a b c f g ha hb hc hf hg
    apply make_map T ha hc _ (by simpa only [and_assoc] using c_compose T a b c f g)
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := hf.2.2.1 x hx
      obtain ⟨z,hz,hz'⟩ := hg.2.2.1 y hy
      exact ⟨z,hz,y,hy,hy',hz'⟩
    · rintro x y z _ _ _ ⟨u,_,hu,hy⟩ ⟨v,_,hv,hz⟩
      have e := hf.2.2.2 x u v hu hv
      subst v
      exact hg.2.2.2 u y z hy hz

include ne T in
theorem terminal_exists : TerminalSpec m r := by
  obtain ⟨z,hz,_⟩ := empty_exists T
  obtain ⟨one,ho,he⟩ := double_hu T hz hz
  have hz' := (he z).mpr (Or.inl rfl)
  refine ⟨one,ho,?_⟩
  intro a ha
  obtain ⟨g,hg,_⟩ := constant_map T ha ho hz'
  refine ⟨g,hg.1,?_⟩
  intro h hh
  apply graph_ext T hh.2 hg.1.2
  intro x y
  have only (u : X) (hu : m u one) : u = z := ((he u).mp hu).elim id id
  constructor
  · intro hx
    obtain ⟨hx',hy⟩ := map_bounds T hh.2 hx
    exact (hg.2 x y).mpr ⟨hx',hy,only y hy⟩
  · intro hx
    obtain ⟨hx',hy⟩ := map_bounds T hg.1.2 hx
    obtain ⟨v,hv,hv'⟩ := hh.2.2.1 x hx'
    have e := (only v hv).trans (only y hy).symm
    exact e ▸ hv'

include ne T in
theorem products_exist : ProductSpec m r := by
  intro a b ha hb
  obtain ⟨c,hc,hp⟩ := product_hu T ha hb
  have L := make_map T hc ha (fun p x => ∃ y, m y b ∧ Pair m p x y) (c_fst T a b c)
    (by intro p hp'; obtain ⟨x,y,hx,hy,h⟩ := (hp p).mp hp'; exact ⟨x,hx,y,hy,h⟩)
    (by rintro p x x' _ _ _ ⟨y,_,h⟩ ⟨y',_,h'⟩; exact (pair_coords T h h').1)
  have K := make_map T hc hb (fun p y => ∃ x, m x a ∧ Pair m p x y) (c_snd T a b c)
    (by intro p hp'; obtain ⟨x,y,hx,hy,h⟩ := (hp p).mp hp'; exact ⟨y,hy,x,hx,h⟩)
    (by rintro p y y' _ _ _ ⟨x,_,h⟩ ⟨x',_,h'⟩; exact (pair_coords T h h').2)
  obtain ⟨l,hl,_⟩ := L
  obtain ⟨k,hk,_⟩ := K
  refine ⟨c,l,k,hc,hp,hl.1,hk.1,hl.2,hk.2,?_⟩
  intro d f g hd hf hg
  apply make_map T hd hc _ (by simpa only [and_assoc] using c_pairing T d c f g)
  · intro t ht
    obtain ⟨x,hx,hfx⟩ := hf.2.2.1 t ht
    obtain ⟨y,hy,hgy⟩ := hg.2.2.1 t ht
    obtain ⟨p,_,hpair⟩ := pair_hu T (hu_mem ha hx) (hu_mem hb hy)
    exact ⟨p,(hp p).mpr ⟨x,y,hx,hy,hpair⟩,x,y,hfx,hgy,hpair⟩
  · rintro t p q _ _ _ ⟨x,y,hx,hy,hp'⟩ ⟨x',y',hx',hy',hq⟩
    have e₁ := hf.2.2.2 t x x' hx hx'
    have e₂ := hg.2.2.2 t y y' hy hy'
    subst x'; subst y'
    exact pair_unique T hp' hq

include ne T in
theorem equalizers_exist : EqualizerSpec m r := by
  intro a b f g ha hb hf hg
  obtain ⟨e,he⟩ := c_equalizer T a f g
  obtain ⟨_,he'⟩ := realize T he (fun x hx => (hu_mem ha hx.1).1)
  have hsub : Sub m e a := fun x hx => ((he' x).mp hx).1
  have hE := hu_sub T ha hsub
  obtain ⟨i,hi,_⟩ := make_map T hE ha (· = ·) (c_inclusion T e a)
    (fun x hx => ⟨x,hsub x hx,rfl⟩) (by intro x y z _ _ _ hy hz; exact hy.symm.trans hz)
  refine ⟨e,i,hE,hi.1,hi.2,he',?_⟩
  intro d h hd hh hc
  have hm : Map m d e h := by
    refine ⟨?_,?_,hh.2.2.2⟩
    · intro p hp
      obtain ⟨x,y,hx,hy,hp'⟩ := hh.2.1 p hp
      exact ⟨x,y,hx,(he' y).mpr ⟨hy,hc x y ⟨p,hp,hp'⟩⟩,hp'⟩
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := hh.2.2.1 x hx
      exact ⟨y,(he' y).mpr ⟨hy,hc x y hy'⟩,hy'⟩
  exact ⟨h,⟨⟨hh.1,hm⟩,fun _ _ => Iff.rfl⟩,fun k hk => graph_ext T hk.1.2 hm hk.2⟩
end DESTHU

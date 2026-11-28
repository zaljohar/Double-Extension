import DESTHU.Graphs
set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHU
universe u
variable {X : Type u} [ne : Nonempty X] {m r : X → X → Prop} (T : Core m r)

include ne T in
theorem exponentials_exist : ExpSpec m r := by
  intro a b ha hb
  obtain ⟨e,he,hExp⟩ := exponential_hu T ha hb
  obtain ⟨c,hc,hp⟩ := product_hu T he ha
  obtain ⟨ev,hev,_⟩ := make_map T hc hb (fun p y => ∃ k x, Pair m p k x ∧ Edge m k x y) (c_eval T c b)
    (by
      intro p hp'
      obtain ⟨k,x,hk,hx,hpair⟩ := (hp p).mp hp'
      obtain ⟨y,hy,hy'⟩ := ((hExp k).mp hk).2.1 x hx
      exact ⟨y,hy,k,x,hpair,hy'⟩)
    (by
      rintro p y y' hp' _ _ ⟨k,x,hk,hy⟩ ⟨k',x',hk',hy'⟩
      obtain ⟨u,v,hu,hv,hpair⟩ := (hp p).mp hp'
      obtain ⟨e₁,e₂⟩ := pair_coords T hk hpair
      obtain ⟨e₃,e₄⟩ := pair_coords T hk' hpair
      subst k; subst x; subst k'; subst x'
      exact ((hExp u).mp hu).2.2 v y y' hy hy')
  refine ⟨e,c,ev,he,hExp,hc,hp,hev.1,hev.2,?_⟩
  intro d da h hd hda hprod hh
  let R (t g : X) : Prop := ∀ x y, m x a → (Edge m g x y ↔ ∃ p, Pair m p t x ∧ Edge m h p y)
  have section_exists (t : X) (ht : m t d) : ∃ g, m g e ∧ R t g := by
    obtain ⟨g,hg,_⟩ := make_map T ha hb (fun x y => ∃ p, Pair m p t x ∧ Edge m h p y) (c_section T a b h t)
      (by
        intro x hx
        obtain ⟨p,_,hp'⟩ := pair_hu T (hu_mem hd ht) (hu_mem ha hx)
        obtain ⟨y,hy,hy'⟩ := hh.2.2.1 p ((hprod p).mpr ⟨t,x,ht,hx,hp'⟩)
        exact ⟨y,hy,p,hp',hy'⟩)
      (by
        rintro x y z _ _ _ ⟨p,hp',hy⟩ ⟨q,hq',hz⟩
        have e' := pair_unique T hp' hq'
        subst q
        exact hh.2.2.2 p y z hy hz)
    refine ⟨g,(hExp g).mpr hg.1.2,?_⟩
    intro x y hx
    constructor
    · exact fun hy => ((hg.2 x y).mp hy).2.2
    · rintro ⟨p,hp',hy⟩
      exact (hg.2 x y).mpr ⟨hx,(map_bounds T hh.2 hy).2,p,hp',hy⟩
  apply make_map T hd he R (c_curry T d e a h) section_exists
  intro t g k _ hg hk hR hR'
  apply graph_ext T ((hExp g).mp hg) ((hExp k).mp hk)
  intro x y
  constructor
  · intro hy
    have hx := (map_bounds T ((hExp g).mp hg) hy).1
    exact (hR' x y hx).mpr ((hR x y hx).mp hy)
  · intro hy
    have hx := (map_bounds T ((hExp k).mp hk) hy).1
    exact (hR x y hx).mpr ((hR' x y hx).mp hy)

include ne T in
theorem monic_iff_injective {a b i : X} (ha : HU m r a) (hb : HU m r b) (hi : Hom m r a b i) :
    Monic m r a b i ↔ InjectiveGraph m i := by
  constructor
  · intro hm x x' y hx hx'
    obtain ⟨z,hz,_⟩ := empty_exists T
    obtain ⟨d,hd,hd'⟩ := double_hu T hz hz
    have hzd := (hd' z).mpr (Or.inl rfl)
    obtain ⟨f,hf,_⟩ := constant_map T hd ha (map_bounds T hi.2 hx).1
    obtain ⟨g,hg,_⟩ := constant_map T hd ha (map_bounds T hi.2 hx').1
    have he : f = g := hm d f g hd hf.1 hg.1 (by
      intro t u v p q hfu hgv hip hiq
      have e₁ := ((hf.2 t u).mp hfu).2.2
      have e₂ := ((hg.2 t v).mp hgv).2.2
      subst u; subst v
      exact (hi.2.2.2 x p y hip hx).trans (hi.2.2.2 x' q y hiq hx').symm)
    have hfx := (hf.2 z x).mpr ⟨hzd,(map_bounds T hi.2 hx).1,rfl⟩
    have hgx := (hg.2 z x').mpr ⟨hzd,(map_bounds T hi.2 hx').1,rfl⟩
    rw [he] at hfx
    exact hg.1.2.2.2 z x x' hfx hgx
  · intro hinj d f h hd hf hh hc
    apply graph_eq_of_sub T hf.2 hh.2
    intro t x hx
    obtain ⟨x',hx',hx''⟩ := hh.2.2.1 t (map_bounds T hf.2 hx).1
    obtain ⟨y,_,hy⟩ := hi.2.2.1 x (map_bounds T hf.2 hx).2
    obtain ⟨y',_,hy'⟩ := hi.2.2.1 x' hx'
    have e := hc t x x' y y' hx hx'' hy hy'
    have ex := hinj x x' y hy (e.symm ▸ hy')
    exact ex.symm ▸ hx''

include ne T in
theorem classifier_exists : ClassifierSpec m r := by
  classical
  obtain ⟨z,hz,hzero⟩ := empty_exists T
  obtain ⟨o,ho,hos⟩ := double_hu T hz hz
  have hzo : m z o := (hos z).mpr (Or.inl rfl)
  have hne : z ≠ o := by intro e; exact hzero z (e.symm ▸ hzo)
  obtain ⟨two,htwo,htwo'⟩ := double_hu T hz ho
  obtain ⟨one,hone,hone'⟩ := double_hu T ho ho
  have hot := (htwo' o).mpr (Or.inr rfl)
  have hzt := (htwo' z).mpr (Or.inl rfl)
  obtain ⟨tr,htr,_⟩ := constant_map T hone htwo hot
  refine ⟨z,o,two,one,tr,htwo,hone,hne,htwo',hone',htr.1,htr.2,?_⟩
  intro a b i ha hb hi hm
  let R (y v : X) := ((∃ x, Edge m i x y) ∧ v = o) ∨ ((¬ ∃ x, Edge m i x y) ∧ v = z)
  obtain ⟨chi,hchi,huniq⟩ := make_map T hb htwo R (c_char T b two i z o)
    (by intro y hy; by_cases h : ∃ x, Edge m i x y; exact ⟨o,hot,Or.inl ⟨h,rfl⟩⟩; exact ⟨z,hzt,Or.inr ⟨h,rfl⟩⟩)
    (by
      intro x y v _ _ _ hy hv
      rcases hy with ⟨hy,rfl⟩ | ⟨hy,rfl⟩ <;> rcases hv with ⟨hv,rfl⟩ | ⟨hv,rfl⟩
      · rfl
      · exact (hv hy).elim
      · exact (hy hv).elim
      · rfl)
  have hinj := (monic_iff_injective T ha hb hi).mp hm
  refine ⟨chi,⟨hchi.1,hchi.2,?_⟩,?_⟩
  · intro d h hd hh hc
    apply make_map T hd ha _ (c_factor T d a h i)
    · intro t ht
      obtain ⟨y,hy,hy'⟩ := hh.2.2.1 t ht
      have hr := ((hchi.2 y o).mp (hc t y hy')).2.2
      rcases hr with ⟨⟨x,hx⟩,_⟩ | ⟨_,e⟩
      · exact ⟨x,(map_bounds T hi.2 hx).1,y,hy',hx⟩
      · exact (hne e.symm).elim
    · rintro t x x' _ _ _ ⟨y,hy,hx⟩ ⟨y',hy',hx'⟩
      have e := hh.2.2.2 t y y' hy hy'
      subst y'
      exact hinj x x' y hx hx'
  · intro q hq
    exact huniq q ⟨hq.1,hq.2.1⟩
end DESTHU

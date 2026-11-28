import DESTHU.NNO
import Mathlib.CategoryTheory.Category.Basic

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTHU
open CategoryTheory
universe u
variable {X : Type u} {m r : X → X → Prop}

abbrev HUObject (m r : X → X → Prop) := {a : X // HU m r a}

abbrev HUArrow (a b : HUObject m r) := {g : X // Hom m r a.val b.val g}

namespace HUArrow

variable [ne : Nonempty X] (T : Core m r)

noncomputable def identity (a : HUObject m r) : HUArrow a a :=
  let h := (category_exists T).1 a.val a.property
  ⟨h.exists.choose, h.exists.choose_spec.1⟩

noncomputable def compose {a b c : HUObject m r} (f : HUArrow a b) (g : HUArrow b c) :
    HUArrow a c :=
  let h := (category_exists T).2 a.val b.val c.val f.val g.val
    a.property b.property c.property f.property g.property
  ⟨h.exists.choose, h.exists.choose_spec.1⟩

theorem identity_edge (a : HUObject m r) (x y : X) :
    Edge m (identity T a).val x y ↔ m x a.val ∧ x = y := by
  have h := ((category_exists T).1 a.val a.property).exists.choose_spec.2 x y
  exact h.trans ⟨fun h => ⟨h.1,h.2.2⟩, fun ⟨hx,e⟩ => ⟨hx,e ▸ hx,e⟩⟩

theorem compose_edge {a b c : HUObject m r} (f : HUArrow a b) (g : HUArrow b c) (x z : X) :
    Edge m (compose T f g).val x z ↔ ∃ y, Edge m f.val x y ∧ Edge m g.val y z := by
  have h := ((category_exists T).2 a.val b.val c.val f.val g.val
    a.property b.property c.property f.property g.property).exists.choose_spec.2 x z
  refine h.trans ⟨fun ⟨_,_,y,_,hf,hg⟩ => ⟨y,hf,hg⟩, ?_⟩
  rintro ⟨y,hf,hg⟩
  obtain ⟨hx,hy⟩ := map_bounds T f.property.2 hf
  exact ⟨hx,(map_bounds T g.property.2 hg).2,y,hy,hf,hg⟩

include T in
theorem eq_of_edges {a b : HUObject m r} {f g : HUArrow a b}
    (h : ∀ x y, Edge m f.val x y ↔ Edge m g.val x y) : f = g :=
  Subtype.ext (graph_ext T f.property.2 g.property.2 h)

include T in
theorem eq_of_edge_subset {a b : HUObject m r} {f g : HUArrow a b}
    (h : ∀ x y, Edge m f.val x y → Edge m g.val x y) : f = g :=
  Subtype.ext (graph_eq_of_sub T f.property.2 g.property.2 h)

@[instance_reducible]
noncomputable def category : Category (HUObject m r) where
  Hom := HUArrow
  id := identity T
  comp := compose T
  id_comp := by
    intro a b f
    apply eq_of_edges T
    intro x z
    rw [compose_edge]
    constructor
    · rintro ⟨y,hy,h⟩
      have e := ((identity_edge T a x y).mp hy).2
      exact e.symm ▸ h
    · intro h
      exact ⟨x,(identity_edge T a x x).mpr ⟨(map_bounds T f.property.2 h).1,rfl⟩,h⟩
  comp_id := by
    intro a b f
    apply eq_of_edges T
    intro x z
    rw [compose_edge]
    constructor
    · rintro ⟨y,h,hy⟩
      have e := ((identity_edge T b y z).mp hy).2
      exact e ▸ h
    · intro h
      exact ⟨z,h,(identity_edge T b z z).mpr ⟨(map_bounds T f.property.2 h).2,rfl⟩⟩
  assoc := by
    intro a b c d f g h
    apply eq_of_edges T
    intro x w
    simp only [compose_edge]
    constructor
    · rintro ⟨z,⟨y,hf,hg⟩,hh⟩
      exact ⟨y,hf,z,hg,hh⟩
    · rintro ⟨y,hf,z,hg,hh⟩
      exact ⟨z,⟨y,hf,hg⟩,hh⟩

theorem monic_iff_cancel {a b : HUObject m r} (i : HUArrow a b) :
    Monic m r a.val b.val i.val ↔
      ∀ (d : HUObject m r) (f h : HUArrow d a), compose T f i = compose T h i → f = h := by
  constructor
  · intro hi d f h e
    apply Subtype.ext
    apply hi d.val f.val h.val d.property f.property h.property
    intro t x x' y y' hf hh hy hy'
    have ey := (compose_edge T f i t y).mpr ⟨x,hf,hy⟩
    have ey' := (compose_edge T h i t y').mpr ⟨x',hh,hy'⟩
    rw [e] at ey
    exact (compose T h i).property.2.2.2 t y y' ey ey'
  · intro hi d f h hd hf hh he
    let d' : HUObject m r := ⟨d,hd⟩
    let f' : HUArrow d' a := ⟨f,hf⟩
    let h' : HUArrow d' a := ⟨h,hh⟩
    change f'.val = h'.val
    apply congrArg (fun v : HUArrow d' a => v.val)
    apply hi d' f' h'
    apply eq_of_edge_subset T
    intro t y hy
    obtain ⟨x,hfx,hiy⟩ := (compose_edge T f' i t y).mp hy
    obtain ⟨x',hx',hhx⟩ := hh.2.2.1 t (map_bounds T hf.2 hfx).1
    obtain ⟨y',_,hiy'⟩ := i.property.2.2.1 x' hx'
    have e := he t x x' y y' hfx hhx hiy hiy'
    exact (compose_edge T h' i t y).mpr ⟨x',hhx,e.symm ▸ hiy'⟩

theorem mono_iff_monic {a b : HUObject m r} (i : HUArrow a b) :
    @Mono (HUObject m r) (category T) a b i ↔
      Monic m r a.val b.val i.val := by
  letI := category T
  rw [monic_iff_cancel T]
  exact ⟨fun hi _ f g eq => hi.right_cancellation f g eq,
    fun hi => ⟨fun {d} f g eq => hi d f g eq⟩⟩

theorem comp_eq_iff {a b c : HUObject m r} (f : HUArrow a b) (g : HUArrow b c)
    (h : HUArrow a c) :
    compose T f g = h ↔ ∀ x y z, Edge m f.val x y → Edge m g.val y z → Edge m h.val x z := by
  constructor
  · intro e x y z hf hg
    rw [← e]
    exact (compose_edge T f g x z).mpr ⟨y,hf,hg⟩
  · intro he
    apply eq_of_edge_subset T
    intro x z hz
    obtain ⟨y,hf,hg⟩ := (compose_edge T f g x z).mp hz
    exact he x y z hf hg

theorem comp_eq_comp_iff {a b c d : HUObject m r}
    (f : HUArrow a b) (g : HUArrow b d) (h : HUArrow a c) (k : HUArrow c d) :
    compose T f g = compose T h k ↔
      ∀ x y z v w, Edge m f.val x y → Edge m g.val y v →
        Edge m h.val x z → Edge m k.val z w → v = w := by
  constructor
  · intro e x y z v w hf hg hh hk
    have hv := (compose_edge T f g x v).mpr ⟨y,hf,hg⟩
    rw [e] at hv
    exact (compose T h k).property.2.2.2 x v w hv ((compose_edge T h k x w).mpr ⟨z,hh,hk⟩)
  · intro he
    apply (comp_eq_iff T f g (compose T h k)).mpr
    intro x y v hf hg
    obtain ⟨z,hz,hh⟩ := h.property.2.2.1 x (map_bounds T f.property.2 hf).1
    obtain ⟨w,_,hk⟩ := k.property.2.2.1 z hz
    have e := he x y z v w hf hg hh hk
    exact (compose_edge T h k x v).mpr ⟨z,hh,e.symm ▸ hk⟩

theorem equalizer_condition {a b d : HUObject m r} (f g : HUArrow a b) (h : HUArrow d a) :
    compose T h f = compose T h g ↔
      ∀ t x, Edge m h.val t x → ∃ y, Edge m f.val x y ∧ Edge m g.val x y := by
  rw [comp_eq_comp_iff]
  constructor
  · intro hc t x hx
    have hm := (map_bounds T h.property.2 hx).2
    obtain ⟨y,_,hy⟩ := f.property.2.2.1 x hm
    obtain ⟨v,_,hv⟩ := g.property.2.2.1 x hm
    have e := hc t x x y v hx hy hx hv
    exact ⟨y,hy,e.symm ▸ hv⟩
  · intro hc t x x' y y' hx hy hx' hy'
    have e := h.property.2.2.2 t x x' hx hx'
    subst x'
    obtain ⟨v,hf,hg⟩ := hc t x hx
    exact (f.property.2.2.2 x y v hy hf).trans (g.property.2.2.2 x v y' hg hy')

theorem inclusion_triangle {a d e : HUObject m r} (i : HUArrow e a)
    (hi : Rep m e.val a.val i.val (· = ·)) (k : HUArrow d e) (h : HUArrow d a) :
    compose T k i = h ↔ ∀ t x, Edge m k.val t x ↔ Edge m h.val t x := by
  have he t x : Edge m (compose T k i).val t x ↔ Edge m k.val t x := by
    rw [compose_edge]
    constructor
    · rintro ⟨y,hk,hy⟩
      exact ((hi y x).mp hy).2.2 ▸ hk
    · intro hk
      have hx := (map_bounds T k.property.2 hk).2
      obtain ⟨y,_,hy⟩ := i.property.2.2.1 x hx
      have e := ((hi x y).mp hy).2.2
      exact ⟨x,hk,e.symm ▸ hy⟩
  exact ⟨fun eq t x => (he t x).symm.trans (eq ▸ Iff.rfl),
    fun hh => eq_of_edges T (fun t x => (he t x).trans (hh t x))⟩

theorem product_triangles {a b c d : HUObject m r}
    (l : HUArrow c a) (k : HUArrow c b) (f : HUArrow d a) (g : HUArrow d b)
    (h : HUArrow d c)
    (hl : Rep m c.val a.val l.val (fun p x => ∃ y, m y b.val ∧ Pair m p x y))
    (hk : Rep m c.val b.val k.val (fun p y => ∃ x, m x a.val ∧ Pair m p x y)) :
    (compose T h l = f ∧ compose T h k = g) ↔
      Rep m d.val c.val h.val
        (fun t p => ∃ x y, Edge m f.val t x ∧ Edge m g.val t y ∧ Pair m p x y) := by
  constructor
  · rintro ⟨el,ek⟩ t p
    constructor
    · intro hp
      obtain ⟨ht,hp'⟩ := map_bounds T h.property.2 hp
      obtain ⟨x,_,hlx⟩ := l.property.2.2.1 p hp'
      obtain ⟨y,_,hky⟩ := k.property.2.2.1 p hp'
      obtain ⟨_,_,y',_,hpair⟩ := (hl p x).mp hlx
      obtain ⟨_,_,x',_,hpair'⟩ := (hk p y).mp hky
      have ey := (pair_coords T hpair hpair').2
      exact ⟨ht,hp',x,y,(comp_eq_iff T h l f).mp el t p x hp hlx,
        (comp_eq_iff T h k g).mp ek t p y hp hky,ey ▸ hpair⟩
    · rintro ⟨ht,hp,x,y,hfx,hgy,hpXY⟩
      obtain ⟨q,hq,htq⟩ := h.property.2.2.1 t ht
      obtain ⟨u,_,hlu⟩ := l.property.2.2.1 q hq
      obtain ⟨v,_,hkv⟩ := k.property.2.2.1 q hq
      obtain ⟨_,_,v',_,hquv⟩ := (hl q u).mp hlu
      obtain ⟨_,_,u',_,hqUV⟩ := (hk q v).mp hkv
      have eu := f.property.2.2.2 t u x ((comp_eq_iff T h l f).mp el t q u htq hlu) hfx
      have ev := g.property.2.2.2 t v y ((comp_eq_iff T h k g).mp ek t q v htq hkv) hgy
      have ev' := (pair_coords T hquv hqUV).2
      have hqXY : Pair m q x y := eu ▸ ev ▸ ev' ▸ hquv
      exact pair_unique T hqXY hpXY ▸ htq
  · intro hr
    constructor
    · apply (comp_eq_iff T h l f).mpr
      intro t p x hp hx
      obtain ⟨_,_,u,v,hfu,_,hpair⟩ := (hr t p).mp hp
      obtain ⟨_,_,y,_,hpair'⟩ := (hl p x).mp hx
      exact (pair_coords T hpair hpair').1 ▸ hfu
    · apply (comp_eq_iff T h k g).mpr
      intro t p y hp hy
      obtain ⟨_,_,u,v,_,hgv,hpair⟩ := (hr t p).mp hp
      obtain ⟨_,_,x,_,hpair'⟩ := (hk p y).mp hy
      exact (pair_coords T hpair hpair').2 ▸ hgv

theorem product_map_edges {a c d da e : HUObject m r}
    (k : HUArrow d e) (l' : HUArrow da d) (r' : HUArrow da a)
    (l : HUArrow c e) (rₐ : HUArrow c a) (j : HUArrow da c)
    (hl' : Rep m da.val d.val l'.val (fun p t => ∃ x, m x a.val ∧ Pair m p t x))
    (hr' : Rep m da.val a.val r'.val (fun p x => ∃ t, m t d.val ∧ Pair m p t x))
    (hl : Rep m c.val e.val l.val (fun p g => ∃ x, m x a.val ∧ Pair m p g x))
    (hr : Rep m c.val a.val rₐ.val (fun p x => ∃ g, m g e.val ∧ Pair m p g x)) :
    (compose T j l = compose T l' k ∧ compose T j rₐ = r') ↔
    Rep m da.val c.val j.val
      (fun p q => ∃ t x g, Pair m p t x ∧ Edge m k.val t g ∧ Pair m q g x) := by
  rw [product_triangles T l rₐ (compose T l' k) r' j hl hr]
  have edges (p q : X) :
      (m p da.val ∧ m q c.val ∧ ∃ g x,
        Edge m (compose T l' k).val p g ∧ Edge m r'.val p x ∧ Pair m q g x) ↔
      (m p da.val ∧ m q c.val ∧ ∃ t x g,
        Pair m p t x ∧ Edge m k.val t g ∧ Pair m q g x) := by
    constructor
    · rintro ⟨hp,hq,g,x,hg,hx,hq'⟩
      obtain ⟨t,ht,hkg⟩ := (compose_edge T l' k p g).mp hg
      obtain ⟨_,_,x',_,hp'⟩ := (hl' p t).mp ht
      obtain ⟨_,_,t',_,hp''⟩ := (hr' p x).mp hx
      exact ⟨hp,hq,t,x,g,(pair_coords T hp' hp'').2 ▸ hp',hkg,hq'⟩
    · rintro ⟨hp,hq,t,x,g,hp',hkg,hq'⟩
      have ht := (map_bounds T k.property.2 hkg).1
      obtain ⟨x',hx',hrx⟩ := r'.property.2.2.1 p hp
      obtain ⟨_,_,t',_,hp''⟩ := (hr' p x').mp hrx
      have ex := (pair_coords T hp'' hp').2
      subst x'
      have hlt := (hl' p t).mpr ⟨hp,ht,x,hx',hp'⟩
      exact ⟨hp,hq,g,x,(compose_edge T l' k p g).mpr ⟨t,hlt,hkg⟩,hrx,hq'⟩
  exact ⟨fun h p q => (h p q).trans (edges p q),
    fun h p q => (h p q).trans (edges p q).symm⟩

theorem evaluation_triangle {a b c d da e : HUObject m r}
    (k : HUArrow d e) (j : HUArrow da c) (ev : HUArrow c b) (h : HUArrow da b)
    (hda : Product m d.val a.val da.val) (hc : Product m e.val a.val c.val)
    (he : Exponential m a.val b.val e.val)
    (hev : Rep m c.val b.val ev.val (fun p y => ∃ g x, Pair m p g x ∧ Edge m g x y))
    (hj : Rep m da.val c.val j.val
      (fun p q => ∃ t x g, Pair m p t x ∧ Edge m k.val t g ∧ Pair m q g x)) :
    compose T j ev = h ↔ Rep m d.val e.val k.val
      (fun t g => ∀ x y, m x a.val →
        (Edge m g x y ↔ ∃ p, Pair m p t x ∧ Edge m h.val p y)) := by
  have evEdge {q g x y : X} (hq : m q c.val) (hp : Pair m q g x) :
      Edge m ev.val q y ↔ Edge m g x y := by
    obtain ⟨v,u,hv,_,hp'⟩ := (hc q).mp hq
    obtain ⟨eg,ex⟩ := pair_coords T hp hp'
    subst v
    subst u
    constructor
    · intro hy
      obtain ⟨_,_,g',x',hp'',he'⟩ := (hev q y).mp hy
      obtain ⟨e₁,e₂⟩ := pair_coords T hp'' hp
      subst g'
      subst x'
      exact he'
    · intro hy
      exact (hev q y).mpr ⟨hq,(map_bounds T ((he g).mp hv) hy).2,g,x,hp,hy⟩
  rw [comp_eq_iff]
  constructor
  · intro hd t g
    have slice {v : X} (hv : Edge m k.val t v) (x y : X) (hx : m x a.val) :
        Edge m v x y ↔ ∃ p, Pair m p t x ∧ Edge m h.val p y := by
      obtain ⟨ht,hve⟩ := map_bounds T k.property.2 hv
      obtain ⟨p,_,hp⟩ := pair_hu T (hu_mem d.property ht) (hu_mem a.property hx)
      obtain ⟨q,_,hq⟩ := pair_hu T (hu_mem e.property hve) (hu_mem a.property hx)
      have hqc := (hc q).mpr ⟨v,x,hve,hx,hq⟩
      have hpd := (hda p).mpr ⟨t,x,ht,hx,hp⟩
      have hj' := (hj p q).mpr ⟨hpd,hqc,t,x,v,hp,hv,hq⟩
      constructor
      · intro hy
        exact ⟨p,hp,hd p q y hj' ((evEdge hqc hq).mpr hy)⟩
      · rintro ⟨p',hp',hy⟩
        have ep := pair_unique T hp' hp
        subst p'
        obtain ⟨w,_,hw⟩ := ev.property.2.2.1 q hqc
        have ey := h.property.2.2.2 p w y (hd p q w hj' hw) hy
        exact (evEdge hqc hq).mp (ey ▸ hw)
    constructor
    · intro hg
      obtain ⟨ht,hge⟩ := map_bounds T k.property.2 hg
      exact ⟨ht,hge,slice hg⟩
    · rintro ⟨ht,hge,hg⟩
      obtain ⟨g',hg',hk⟩ := k.property.2.2.1 t ht
      have eg : g' = g := graph_eq_of_sub T ((he g').mp hg') ((he g).mp hge)
        (fun x y hxy =>
          have hx := (map_bounds T ((he g').mp hg') hxy).1
          (hg x y hx).mpr ((slice hk x y hx).mp hxy))
      exact eg ▸ hk
  · intro hk p q y hp hq
    obtain ⟨_,hqc,t,x,g,hpt,hkg,hqg⟩ := (hj p q).mp hp
    obtain ⟨v,u,_,hu,hproduct⟩ := (hc q).mp hqc
    have ex := (pair_coords T hqg hproduct).2
    obtain ⟨p',hp',hpy⟩ := ((hk t g).mp hkg).2.2 x y (ex.symm ▸ hu)
      |>.mp ((evEdge hqc hqg).mp hq)
    exact pair_unique T hp' hpt ▸ hpy


theorem classifier_square {d b one two : HUObject m r} {o : X}
    (h : HUArrow d b) (chi : HUArrow b two) (j : HUArrow d one) (tr : HUArrow one two)
    (ht : Rep m one.val two.val tr.val (fun _ y => y = o)) :
    compose T h chi = compose T j tr ↔
      ∀ t y, Edge m h.val t y → Edge m chi.val y o := by
  rw [comp_eq_comp_iff]
  constructor
  · intro hc t y hy
    have ⟨hd,hb⟩ := map_bounds T h.property.2 hy
    obtain ⟨v,_,hv⟩ := chi.property.2.2.1 y hb
    obtain ⟨p,hp,hj⟩ := j.property.2.2.1 t hd
    obtain ⟨w,_,hw⟩ := tr.property.2.2.1 p hp
    have e := (hc t y p v w hy hv hj hw).trans ((ht p w).mp hw).2.2
    exact e ▸ hv
  · intro hc t y p v w hy hv _ hw
    exact (chi.property.2.2.2 y v o hv (hc t y hy)).trans (((ht p w).mp hw).2.2).symm

theorem classifier_factor {a b d : HUObject m r} (i : HUArrow a b)
    (h : HUArrow d b) (k : HUArrow d a) (hi : InjectiveGraph m i.val) :
    compose T k i = h ↔ Rep m d.val a.val k.val
      (fun t x => ∃ y, Edge m h.val t y ∧ Edge m i.val x y) := by
  rw [comp_eq_iff]
  constructor
  · intro he t x
    constructor
    · intro hx
      obtain ⟨ht,hxa⟩ := map_bounds T k.property.2 hx
      obtain ⟨y,_,hy⟩ := i.property.2.2.1 x hxa
      exact ⟨ht,hxa,y,he t x y hx hy,hy⟩
    · rintro ⟨ht,_,y,hy,hiy⟩
      obtain ⟨v,hv,hkv⟩ := k.property.2.2.1 t ht
      obtain ⟨w,_,hiw⟩ := i.property.2.2.1 v hv
      have e := h.property.2.2.2 t w y (he t v w hkv hiw) hy
      have ev := hi v x y (e ▸ hiw) hiy
      exact ev ▸ hkv
  · intro he t x y hx hy
    obtain ⟨_,_,w,hw,hiw⟩ := (he t x).mp hx
    exact i.property.2.2.2 x w y hiw hy ▸ hw


theorem nno_equations {a w one : HUObject m r} {z b : X}
    (zero : HUArrow one w) (pt : HUArrow one a) (s : HUArrow w w)
    (f : HUArrow a a) (g : HUArrow w a)
    (hone : Double m one.val z z)
    (hz : Rep m one.val w.val zero.val (fun _ y => y = z))
    (hb : Rep m one.val a.val pt.val (fun _ y => y = b))
    (hs : Rep m w.val w.val s.val (Succ m)) :
    ClosedRel m w.val a.val z b f.val g.val ↔
      compose T zero g = pt ∧ compose T s g = compose T g f := by
  have h0 : Edge m g.val z b ↔ compose T zero g = pt := by
    rw [comp_eq_iff]
    constructor
    · intro he t n y ht hn
      have en := ((hz t n).mp ht).2.2
      subst n
      exact (hb t y).mpr ⟨((hz t z).mp ht).1,(map_bounds T g.property.2 hn).2,
        g.property.2.2.2 z y b hn he⟩
    · intro he
      have h1 := (hone z).mpr (Or.inl rfl)
      obtain ⟨n,_,hn⟩ := zero.property.2.2.1 z h1
      have en := ((hz z n).mp hn).2.2
      subst n
      obtain ⟨y,_,hy⟩ := g.property.2.2.1 z ((hz z z).mp hn).2.1
      exact ((hb z y).mp (he z z y hn hy)).2.2 ▸ hy
  refine and_congr h0 ?_
  constructor
  · intro hc
    symm
    apply (comp_eq_iff T g f (compose T s g)).mpr
    intro n x y hnx hxy
    obtain ⟨q,hq,hnq⟩ := s.property.2.2.1 n (map_bounds T g.property.2 hnx).1
    obtain ⟨hn,_,hsq⟩ := (hs n q).mp hnq
    obtain ⟨_,hx⟩ := map_bounds T g.property.2 hnx
    exact (compose_edge T s g n y).mpr
      ⟨q,hnq,hc n q x y hn hq hx (map_bounds T f.property.2 hxy).2 hsq hnx hxy⟩
  · intro hc n q x y hn hq _ _ hsq hnx hxy
    have he := (compose_edge T g f n y).mpr ⟨x,hnx,hxy⟩
    rw [← hc] at he
    obtain ⟨v,hnv,hvy⟩ := (compose_edge T s g n y).mp he
    have ev := s.property.2.2.2 n v q hnv ((hs n q).mpr ⟨hn,hq,hsq⟩)
    exact ev ▸ hvy

theorem product_universal {a b c : HUObject m r} (hc : Product m a.val b.val c.val) :
    ∃ (l : HUArrow c a) (k : HUArrow c b),
      Rep m c.val a.val l.val (fun p x => ∃ y, m y b.val ∧ Pair m p x y) ∧
      Rep m c.val b.val k.val (fun p y => ∃ x, m x a.val ∧ Pair m p x y) ∧
      ∀ (d : HUObject m r) (f : HUArrow d a) (g : HUArrow d b),
        ∃! h : HUArrow d c, compose T h l = f ∧ compose T h k = g := by
  obtain ⟨c',l,k,_,hc',hl,hk,hlr,hkr,hfactor⟩ :=
    products_exist T a.val b.val a.property b.property
  have ec := T.ext1 c' c.val (fun x => (hc' x).trans (hc x).symm)
  subst c'
  let l' : HUArrow c a := ⟨l,hl⟩
  let k' : HUArrow c b := ⟨k,hk⟩
  refine ⟨l',k',hlr,hkr,?_⟩
  intro d f g
  obtain ⟨h,hh,uniq⟩ := hfactor d.val f.val g.val d.property f.property g.property
  let h' : HUArrow d c := ⟨h,hh.1⟩
  exact ⟨h',(product_triangles T l' k' f g h' hlr hkr).mpr hh.2,
    fun v hv => Subtype.ext (uniq v.val ⟨v.property,
      (product_triangles T l' k' f g v hlr hkr).mp hv⟩)⟩

theorem categorical_products (a b : HUObject m r) :
    ∃ (c : HUObject m r) (l : HUArrow c a) (k : HUArrow c b),
      Product m a.val b.val c.val ∧
      ∀ (d : HUObject m r) (f : HUArrow d a) (g : HUArrow d b),
        ∃! h : HUArrow d c, compose T h l = f ∧ compose T h k = g := by
  obtain ⟨c,hc,hprod⟩ := product_hu T a.property b.property
  let c' : HUObject m r := ⟨c,hc⟩
  obtain ⟨l,k,_,_,hu⟩ := product_universal T (c := c') hprod
  exact ⟨c',l,k,hprod,hu⟩

theorem categorical_equalizers (a b : HUObject m r) (f g : HUArrow a b) :
    ∃ (e : HUObject m r) (i : HUArrow e a),
      compose T i f = compose T i g ∧
      ∀ (d : HUObject m r) (h : HUArrow d a), compose T h f = compose T h g →
        ∃! k : HUArrow d e, compose T k i = h := by
  obtain ⟨e,i,he,hi,hir,hm,hfactor⟩ :=
    equalizers_exist T a.val b.val f.val g.val a.property b.property f.property g.property
  let e' : HUObject m r := ⟨e,he⟩
  let i' : HUArrow e' a := ⟨i,hi⟩
  refine ⟨e',i',?_,?_⟩
  · apply (equalizer_condition T f g i').mpr
    intro t x hx
    have ht := ((hir t x).mp hx).1
    have eq := ((hir t x).mp hx).2.2
    exact eq ▸ ((hm t).mp ht).2
  · intro d h hh
    obtain ⟨k,hk,hu⟩ := hfactor d.val h.val d.property h.property
      ((equalizer_condition T f g h).mp hh)
    let k' : HUArrow d e' := ⟨k,hk.1⟩
    exact ⟨k',(inclusion_triangle T i' hir k' h).mpr hk.2,fun v hv =>
      Subtype.ext (hu v.val ⟨v.property,(inclusion_triangle T i' hir v h).mp hv⟩)⟩

theorem categorical_exponentials (a b : HUObject m r) :
    ∃ (e c : HUObject m r) (ev : HUArrow c b) (l : HUArrow c e) (k : HUArrow c a),
      Product m e.val a.val c.val ∧
      (∀ (d : HUObject m r) (f : HUArrow d e) (g : HUArrow d a),
        ∃! j : HUArrow d c, compose T j l = f ∧ compose T j k = g) ∧
      ∀ (d da : HUObject m r), Product m d.val a.val da.val → ∀ (h : HUArrow da b),
        ∃ (l' : HUArrow da d) (k' : HUArrow da a),
          (∀ (q : HUObject m r) (f : HUArrow q d) (g : HUArrow q a),
            ∃! j : HUArrow q da, compose T j l' = f ∧ compose T j k' = g) ∧
          ∃! f : HUArrow d e, ∃ j : HUArrow da c,
            compose T j l = compose T l' f ∧ compose T j k = k' ∧ compose T j ev = h := by
  obtain ⟨e,c,ev,he,hExp,hc,hprod,hev,hevR,hcurry⟩ :=
    exponentials_exist T a.val b.val a.property b.property
  let e' : HUObject m r := ⟨e,he⟩
  let c' : HUObject m r := ⟨c,hc⟩
  let ev' : HUArrow c' b := ⟨ev,hev⟩
  obtain ⟨l,k,hl,hk,hpair⟩ := product_universal T (a := e') (b := a) (c := c') hprod
  refine ⟨e',c',ev',l,k,hprod,hpair,?_⟩
  intro d da hda h
  obtain ⟨l',k',hl',hk',hpair'⟩ := product_universal T (a := d) (b := a) (c := da) hda
  refine ⟨l',k',hpair',?_⟩
  obtain ⟨f,hf,huniq⟩ := hcurry d.val da.val h.val d.property da.property hda h.property
  let f' : HUArrow d e' := ⟨f,hf.1⟩
  obtain ⟨j,hj,_⟩ := hpair da (compose T l' f') k'
  refine ⟨f',⟨j,hj.1,hj.2,?_⟩,?_⟩
  · have hjR := (product_map_edges T f' l' k' l k j hl' hk' hl hk).mp hj
    exact (evaluation_triangle T f' j ev' h hda hprod hExp hevR hjR).mpr hf.2
  · rintro v ⟨j',hj₁,hj₂,hjev⟩
    have hjR := (product_map_edges T v l' k' l k j' hl' hk' hl hk).mp ⟨hj₁,hj₂⟩
    exact Subtype.ext (huniq v.val ⟨v.property,
      (evaluation_triangle T v j' ev' h hda hprod hExp hevR hjR).mp hjev⟩)


include ne T in
theorem singleton_terminal {one : HUObject m r} {z : X}
    (hs : Double m one.val z z) (a : HUObject m r) : ∃! _ : HUArrow a one, True := by
  have hz := (hs z).mpr (Or.inl rfl)
  obtain ⟨f,hf,_⟩ := constant_map T a.property one.property hz
  let f' : HUArrow a one := ⟨f,hf.1⟩
  refine ⟨f',trivial,?_⟩
  intro g _
  apply eq_of_edge_subset T
  intro x y hy
  obtain ⟨hx,hy'⟩ := map_bounds T g.property.2 hy
  exact (hf.2 x y).mpr ⟨hx,hy',((hs y).mp hy').elim id id⟩

def IsClassifierSquare {a b one two : HUObject m r} (i : HUArrow a b)
    (chi : HUArrow b two) (j : HUArrow a one) (tr : HUArrow one two) : Prop :=
  compose T i chi = compose T j tr ∧
    ∀ (d : HUObject m r) (h : HUArrow d b) (v : HUArrow d one),
      compose T h chi = compose T v tr →
      ∃! k : HUArrow d a, compose T k i = h ∧ compose T k j = v

theorem categorical_classifier :
    ∃ (one two : HUObject m r) (tr : HUArrow one two),
      (∀ d : HUObject m r, ∃! _ : HUArrow d one, True) ∧
      ∀ (a b : HUObject m r) (i : HUArrow a b),
        (∀ (d : HUObject m r) (f h : HUArrow d a), compose T f i = compose T h i → f = h) →
        ∃ j : HUArrow a one, ∃! chi : HUArrow b two, IsClassifierSquare T i chi j tr := by
  obtain ⟨z,o,two,one,tr,htwo,hone,hne,h2,h1,htr,htrR,hclass⟩ := classifier_exists T
  let one' : HUObject m r := ⟨one,hone⟩
  let two' : HUObject m r := ⟨two,htwo⟩
  let tr' : HUArrow one' two' := ⟨tr,htr⟩
  have terminal (d : HUObject m r) := singleton_terminal T (one := one') h1 d
  refine ⟨one',two',tr',terminal,?_⟩
  intro a b i hm
  have hi := (monic_iff_cancel T i).mpr hm
  have hinj := (monic_iff_injective T a.property b.property i.property).mp hi
  obtain ⟨j,_,_⟩ := terminal a
  obtain ⟨chi,⟨hchi,hchiR,hfactor⟩,_⟩ :=
    hclass a.val b.val i.val a.property b.property i.property hi
  let chi' : HUArrow b two' := ⟨chi,hchi⟩
  have truth {y : X} (hy : m y b.val) :
      Edge m chi y o ↔ ∃ x, Edge m i.val x y := by
    constructor
    · intro hc
      rcases ((hchiR y o).mp hc).2.2 with ⟨hx,_⟩ | ⟨_,eq⟩
      · exact hx
      · exact (hne eq.symm).elim
    · intro hx
      exact (hchiR y o).mpr ⟨hy,(h2 o).mpr (Or.inr rfl),Or.inl ⟨hx,rfl⟩⟩
  refine ⟨j,chi',⟨?_,?_⟩,?_⟩
  · exact (classifier_square T i chi' j tr' htrR).mpr
      (fun t y hy => (truth (map_bounds T i.property.2 hy).2).mpr ⟨t,hy⟩)
  · intro d h v hh
    obtain ⟨k,hk,hu⟩ := hfactor d.val h.val d.property h.property
      ((classifier_square T h chi' v tr' htrR).mp hh)
    let k' : HUArrow d a := ⟨k,hk.1⟩
    obtain ⟨q,_,hq⟩ := terminal d
    exact ⟨k',⟨(classifier_factor T i h k' hinj).mpr hk.2,
      (hq (compose T k' j) trivial).trans (hq v trivial).symm⟩,
      fun k'' hk'' => Subtype.ext (hu k''.val
        ⟨k''.property,(classifier_factor T i h k'' hinj).mp hk''.1⟩)⟩
  · intro q hq
    have qtruth {y : X} (hy : m y b.val) : Edge m q.val y o ↔ ∃ x, Edge m i.val x y := by
      constructor
      · intro hqy
        obtain ⟨g,hg,_⟩ := constant_map T one'.property b.property hy
        let g' : HUArrow one' b := ⟨g,hg.1⟩
        let v := identity T one'
        have hsq := (classifier_square T g' q v tr' htrR).mpr (by
          intro x y' hxy
          have e := ((hg.2 x y').mp hxy).2.2
          exact e.symm ▸ hqy)
        obtain ⟨k,hk,_⟩ := hq.2 one' g' v hsq
        have hoo := (h1 o).mpr (Or.inl rfl)
        have hgy := (hg.2 o y).mpr ⟨hoo,hy,rfl⟩
        change Edge m g'.val o y at hgy
        rw [← hk.1] at hgy
        obtain ⟨x,_,hx⟩ := (compose_edge T k i o y).mp hgy
        exact ⟨x,hx⟩
      · rintro ⟨x,hx⟩
        exact (classifier_square T i q j tr' htrR).mp hq.1 x y hx
    apply eq_of_edge_subset T
    intro y v hv
    obtain ⟨hy,hv'⟩ := map_bounds T q.property.2 hv
    rcases (h2 v).mp hv' with e | e
    · subst v
      refine (hchiR y z).mpr ⟨hy,hv',Or.inr ⟨?_,rfl⟩⟩
      intro hx
      have ho := (qtruth hy).mpr hx
      exact hne (q.property.2.2.2 y z o hv ho)
    · subst v
      exact (truth hy).mpr ((qtruth hy).mp hv)


theorem categorical_nno :
    ∃ (z : X) (w one : HUObject m r) (zero : HUArrow one w) (s : HUArrow w w),
      Zero m z ∧ (∀ n, m n w.val ↔ NatPred m z n) ∧
      (∀ a : HUObject m r, ∃! _ : HUArrow a one, True) ∧
      Rep m one.val w.val zero.val (fun _ y => y = z) ∧
      Rep m w.val w.val s.val (Succ m) ∧
      ∀ (a : HUObject m r) (pt : HUArrow one a) (f : HUArrow a a),
        ∃! g : HUArrow w a, compose T zero g = pt ∧ compose T s g = compose T g f := by
  obtain ⟨z,w,one,zero,s,hz,hw,hN,_,hone,hd,hzero,hzr,hs,hsr,hrec⟩ := nno_exists T
  let w' : HUObject m r := ⟨w,hw⟩
  let one' : HUObject m r := ⟨one,hone⟩
  let zero' : HUArrow one' w' := ⟨zero,hzero⟩
  let s' : HUArrow w' w' := ⟨s,hs⟩
  refine ⟨z,w',one',zero',s',hz,hN,singleton_terminal T hd,hzr,hsr,?_⟩
  intro a pt f
  obtain ⟨b,hb,hpt⟩ := pt.property.2.2.1 z ((hd z).mpr (Or.inl rfl))
  have hptr : Rep m one a.val pt.val (fun _ y => y = b) := by
    intro x y
    constructor
    · intro he
      obtain ⟨hx,hy⟩ := map_bounds T pt.property.2 he
      have ex := ((hd x).mp hx).elim id id
      subst x
      exact ⟨hx,hy,pt.property.2.2.2 z y b he hpt⟩
    · rintro ⟨hx,_,rfl⟩
      exact (((hd x).mp hx).elim id id).symm ▸ hpt
  obtain ⟨g,hg,huniq⟩ := hrec a.val b f.val a.property hb f.property
  let g' : HUArrow w' a := ⟨g,hg.1⟩
  refine ⟨g',(nno_equations T zero' pt s' f g' hd hzr hptr hsr).mp hg.2,?_⟩
  intro k hk
  exact Subtype.ext (huniq k.val
    ⟨k.property,(nno_equations T zero' pt s' f k hd hzr hptr hsr).mpr hk⟩)

end HUArrow
end DESTHU

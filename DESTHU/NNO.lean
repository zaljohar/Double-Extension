import DESTHU.Topos
set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTHU
universe u
variable {X : Type u} [ne : Nonempty X] {m r : X → X → Prop} (T : Core m r)

def GoodNat (m r : X → X → Prop) (z n : X) : Prop :=
  Uniform m r n ∧ (∀ y, m y n → Uniform m r y) ∧ Trans m n ∧ ¬ m n n ∧ ∀ y, m y n → NatPred m z y

include ne T in
theorem good_numbers {z : X} (hz : Zero m z) : ∀ n, NatPred m z n → GoodNat m r z n := by
  have h0 : GoodNat m r z z := ⟨uniform_of_members T (fun x hx => (hz x hx).elim),
    (fun x hx => (hz x hx).elim), (fun _ y _ hy => (hz y hy).elim), hz z, fun x hx => (hz x hx).elim⟩
  have hs : ∀ n s, NatPred m z n → Succ m n s → GoodNat m r z n → GoodNat m r z s := by
    intro n s hn hs hg
    obtain ⟨hu,hum,ht,hir,hN⟩ := hg
    have hmem : ∀ x, m x s → Uniform m r x := by
      intro x hx
      rcases (hs x).mp hx with hx | rfl
      · exact hum x hx
      · exact hu
    have hns : m n s := (hs n).mpr (Or.inr rfl)
    refine ⟨uniform_of_members T hmem,hmem,?_,?_,?_⟩
    · intro x y hxy hy
      rcases (hs y).mp hy with hy | rfl
      · exact (hs x).mpr (Or.inl (ht x y hxy hy))
      · exact (hs x).mpr (Or.inl hxy)
    · intro hself
      rcases (hs s).mp hself with hsn | e
      · exact hir (ht n s hns hsn)
      · exact hir (e ▸ hns)
    · intro y hy
      rcases (hs y).mp hy with hy | rfl
      · exact hN y hy
      · exact hn
  have h := i_goodnat T z hz (by simpa only [GoodNat, and_assoc] using h0)
    (by intro n s hn hsucc h; simpa only [GoodNat, and_assoc] using hs n s hn hsucc (by simpa only [GoodNat, and_assoc] using h))
  intro n hn
  simpa only [GoodNat, and_assoc] using h n hn

include ne T in
theorem succ_unique {n s s' : X} (h : Succ m n s) (h' : Succ m n s') : s = s' :=
  T.ext1 s s' (fun x => (h x).trans (h' x).symm)

include ne T in
theorem nat_succ_exists {z n : X} (hz : Zero m z) (hn : NatPred m z n) : ∃ s, Succ m n s ∧ NatPred m z s := by
  obtain ⟨s,hs⟩ := c_succ T n
  have hg := good_numbers T hz n hn
  obtain ⟨_,he⟩ := realize T hs (by intro x hx; rcases hx with hx | rfl; exact hg.2.1 x hx; exact hg.1)
  refine ⟨s,he,?_⟩
  intro a ha
  obtain ⟨s',hs',hsa⟩ := ha.2 n (hn a ha)
  exact succ_unique T hs' he ▸ hsa

include ne T in
theorem omega_exists : ∃ z w, Zero m z ∧ HU m r z ∧ HU m r w ∧ (∀ n, m n w ↔ NatPred m z n) ∧ Ind m z w := by
  obtain ⟨z,hzH,hz⟩ := empty_exists T
  obtain ⟨w,hw⟩ := c_omega T z
  obtain ⟨hwu,he⟩ := realize T hw (fun n hn => (good_numbers T hz n hn).1)
  have ht : Trans m w := fun x y hxy hy => (he x).mpr ((good_numbers T hz y ((he y).mp hy)).2.2.2.2 x hxy)
  have hu : ∀ x, m x w → Uniform m r x := fun x hx => (good_numbers T hz x ((he x).mp hx)).1
  refine ⟨z,w,hz,hzH,⟨hwu,w,ht,hu,fun _ h => h⟩,he,?_⟩
  refine ⟨(he z).mpr (fun a ha => ha.1),?_⟩
  intro n hn
  obtain ⟨s,hs,hsn⟩ := nat_succ_exists T hz ((he n).mp hn)
  exact ⟨s,hs,(he s).mpr hsn⟩

theorem no_succ_zero {z n : X} (hz : Zero m z) (hs : Succ m n z) : False := hz n ((hs n).mpr (Or.inr rfl))

include ne T in
theorem nat_succ_injective {z n k s : X} (hz : Zero m z) (hn : NatPred m z n) (hk : NatPred m z k)
    (hs : Succ m n s) (hs' : Succ m k s) : n = k := by
  have hnk := (hs' n).mp ((hs n).mpr (Or.inr rfl))
  have hkn := (hs k).mp ((hs' k).mpr (Or.inr rfl))
  rcases hnk with hnk | e
  · rcases hkn with hkn | e
    · have hg := good_numbers T hz n hn
      exact (hg.2.2.2.1 (hg.2.2.1 n k hnk hkn)).elim
    · exact e.symm
  · exact e

include ne T in
theorem internal_recursion {z w a b f : X} (hz : Zero m z) (hw : HU m r w)
    (hN : ∀ n, m n w ↔ NatPred m z n) (hind : Ind m z w)
    (ha : HU m r a) (hb : m b a) (hf : Hom m r a a f) :
    ∃! g, Hom m r w a g ∧ ClosedRel m w a z b f g := by
  obtain ⟨g,hgH,hvalid,hg⟩ := collect_graph T hw ha (LeastRel m w a z b f) (c_least T w a z b f)
  have hclosed : ClosedRel m w a z b f g := by
    refine ⟨(hg z b).mpr ⟨hind.1,hb,fun k hk => hk.1⟩,?_⟩
    intro n s x y hn hs hx hy hsucc hnx hxy
    apply (hg s y).mpr
    refine ⟨hs,hy,?_⟩
    intro k hk
    exact hk.2 n s x y hn hs hx hy hsucc (((hg n x).mp hnx).2.2 k hk) hxy
  let R (n x : X) := (n = z ∧ x = b) ∨ ∃ k y, m k w ∧ m y a ∧ Succ m k n ∧ Edge m g k y ∧ Edge m f y x
  obtain ⟨h,hhH,hvalid',hh⟩ := collect_graph T hw ha R (by simpa only [and_assoc] using c_generated T w a z b f g)
  have hsub : ∀ n x, Edge m h n x → Edge m g n x := by
    intro n x he
    obtain ⟨hn,hx,hr⟩ := (hh n x).mp he
    rcases hr with ⟨rfl,rfl⟩ | ⟨k,y,hk,hy,hs,hky,hyx⟩
    · exact hclosed.1
    · exact hclosed.2 k n y x hk hn hy hx hs hky hyx
  have hhclosed : ClosedRel m w a z b f h := by
    refine ⟨(hh z b).mpr ⟨hind.1,hb,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro n s x y hn hs hx hy hsucc hnx hxy
    exact (hh s y).mpr ⟨hs,hy,Or.inr ⟨n,x,hn,hx,hsucc,hsub n x hnx,hxy⟩⟩
  have exactR (n x : X) : Edge m g n x ↔ m n w ∧ m x a ∧ R n x := by
    constructor
    · intro he
      exact (hh n x).mp (((hg n x).mp he).2.2 h hhclosed)
    · exact fun he => hsub n x ((hh n x).mpr he)
  let P (n : X) := ∃ y, m y a ∧ Edge m g n y ∧ ∀ v, Edge m g n v → v = y
  have p0 : P z := by
    refine ⟨b,hb,hclosed.1,?_⟩
    intro v hv
    rcases ((exactR z v).mp hv).2.2 with ⟨_,e⟩ | ⟨k,y,_,_,hs,_,_⟩
    · exact e
    · exact (no_succ_zero hz hs).elim
  have pstep : ∀ n s, NatPred m z n → Succ m n s → P n → P s := by
    intro n s hn hs hP
    obtain ⟨x,hx,hgx,huniq⟩ := hP
    obtain ⟨y,hy,hfy⟩ := hf.2.2.1 x hx
    have hn' := (hN n).mpr hn
    obtain ⟨s',hs',hsm⟩ := hind.2 n hn'
    have hsm' : m s w := succ_unique T hs' hs ▸ hsm
    refine ⟨y,hy,hclosed.2 n s x y hn' hsm' hx hy hs hgx hfy,?_⟩
    intro v hv
    rcases ((exactR s v).mp hv).2.2 with ⟨e,_⟩ | ⟨k,u,hk,hu,hks,hgku,hfuv⟩
    · exact (no_succ_zero hz (e ▸ hs)).elim
    · have e := nat_succ_injective T hz hn ((hN k).mp hk) hs hks
      subst k
      have e' := huniq u hgku
      subst u
      exact hf.2.2.2 x v y hfuv hfy
  have allP : ∀ n, NatPred m z n → P n := by
    have hi := i_recursion T z w a g hz (by simpa only [P, and_assoc] using p0)
      (by intro n s hn hs hp; simpa only [P, and_assoc] using pstep n s hn hs (by simpa only [P, and_assoc] using hp))
    intro n hn
    simpa only [P, and_assoc] using hi n hn
  have hmap : Map m w a g := by
    refine ⟨hvalid,?_,?_⟩
    · intro n hn
      obtain ⟨y,hy,he,_⟩ := allP n ((hN n).mp hn)
      exact ⟨y,hy,he⟩
    · intro n x y hx hy
      obtain ⟨v,_,_,huniq⟩ := allP n ((hN n).mp ((hg n x).mp hx).1)
      exact (huniq x hx).trans (huniq y hy).symm
  refine ⟨g,⟨⟨hgH,hmap⟩,hclosed⟩,?_⟩
  intro k hk
  exact (graph_eq_of_sub T hmap hk.1.2 (fun n x he => ((hg n x).mp he).2.2 k hk.2)).symm

include ne T in
theorem nno_exists : NNOSpec m r := by
  obtain ⟨z,w,hz,hzH,hw,hN,hind⟩ := omega_exists T
  obtain ⟨one,ho,he⟩ := double_hu T hzH hzH
  obtain ⟨zero,hzero,_⟩ := constant_map T ho hw hind.1
  obtain ⟨s,hs,_⟩ := make_map T hw hw (Succ m) (c_successor T w)
    (by intro n hn; obtain ⟨s,hs,hsn⟩ := hind.2 n hn; exact ⟨s,hsn,hs⟩)
    (by intro n s s' _ _ _ hs hs'; exact succ_unique T hs hs')
  exact ⟨z,w,one,zero,s,hz,hw,hN,hind,ho,he,hzero.1,hzero.2,hs.1,hs.2,
    fun a b f ha hb hf => internal_recursion T hz hw hN hind ha hb hf⟩
end DESTHU

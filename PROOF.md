# The hereditarily uniform realm of DEST is an elementary topos with NNO

## Statement and assumptions

Write `m` for first membership, `r` for second membership and U(a) for agreement of the two extensions. Use both extensionalities, comprehension for every first-language formula with finitely many parameters, relational natural induction B5 for full-language formulas, and

    UC2: (∀x (x r a → U(x))) → U(a).

These are a sufficient fragment of DEST + U(V) + UP + UC2. Here U(V) means there is a uniform universal object; UP means that the first-subset powerset of a uniform object exists uniformly. Neither of those two axioms nor the original guarded uniformity scheme is needed in the proof. The original B5 is the relational induction scheme using N_z(n) = “n belongs to every inductive object containing zero z”; successor is specified extensionally, not assumed as a primitive total operation. The archive's reference specifies this relational version of B5, with induction restricted to first-order formulas.

HU(a) means U(a) and there is a first-transitive object t with all first-members uniform and a ⊆₁ t. All sets, products, functions, and membership below use first membership unless explicitly marked otherwise. The theorem is about the definable class of HU objects, with internally coded Kuratowski function graphs as arrows. It is not a theorem asserting that this class is an object of DEST.

## 1. Collection and hereditary closure

For any first-language formula φ(x) (parameters arbitrary), comprehension gives c with x r c iff φ(x). If every satisfying object is uniform, UC2 makes c uniform, and therefore x m c iff φ(x). This is the only collection rule used below. In particular, if all first-members of a are uniform, collect φ(x) = x m a and use first extensionality: the representative equals a, so a is uniform. No full-language comprehension is needed.

If a is HU with witness t and x m a, then x m t, so x is uniform; by transitivity every member of x lies in t. Thus x is HU. If b ⊆ a and a is HU, b has only uniform members and inherits the witness t, so b is HU. This includes subsets defined with nonuniform parameters, as long as the defining formula is first-language.

If all first-members of a are uniform, each first-subset of a has only uniform members and hence is uniform. Collect the first-language predicate x ⊆ a to form a uniform powerset P(a). If a is HU with transitive witness t, then P(t) exists by the same argument, all of its members are uniform, and it is transitive: if x m y m P(t), then x m t and hence x ⊆ t. Every member of P(a) lies in P(t), so P(a) is HU.

The union of two transitive uniform-member witnesses exists by collecting x m t_a or x m t_b. It is transitive with uniform members. Write t for this common witness of a,b. Since a,b ⊆ t, both belong to P(t); their unordered pair, collected by x=a or x=b, is a subset of P(t), which is HU (t itself is HU with witness t). This proves pairing of HU objects and, by iteration, Kuratowski pairing. The empty object exists by collection of false, is uniform by UC2 and witnesses its own hereditary uniformity.

For x m a and y m b, x,y m t; {x} and {x,y} are subsets of t; hence the pair <x,y> is a subset of P(t), i.e. belongs to P(P(t)). The collection of exactly such pairs is HU, being a subset of the HU bound P(P(t)). This gives a×b. First extensionality proves ordinary ordered-pair uniqueness and coordinate recovery, even without Foundation. In particular, every internally coded graph from a to b is a subset of a×b and hence HU. The collection of all graphs satisfying the first-language total-function predicate is HU, being a subset of P(a×b). This is b^a.

General graph construction used throughout: if R(x,y) is first-language, collect pair codes p for which ∃x∈a ∃y∈b (Pair(p,x,y) and R(x,y)). The resulting graph is HU by the product bound. If R is total and single-valued on the indicated bounds, it is a function graph. This step is not comprehension over arbitrary metatheoretic functions or predicates: the source generates concrete first-order formula codes for every R used below. Equality of total function graphs follows from pointwise equality by first extensionality and uniqueness of pair codes.

## 2. Category and finite limits

Objects are HU objects, morphisms are internal function graphs. Identity is the diagonal graph; composition of f:a→b and g:b→c has edge (x,z) iff ∃y∈b (f(x)=y and g(y)=z). These are first-language formulas, so the preceding graph construction applies. Identity and associativity follow from the pointwise equations and graph extensionality.

The singleton of zero is terminal: the unique map into it is constant at zero. For a×b, the projection graphs take the unique first and second coordinates. Given f:d→a and g:d→b, the pairing map sends t to <f(t),g(t)>. It is internal by the graph construction and is uniquely characterized by the two projections. Hence these are categorical products.

For f,g:a→b, collect the subset e={x∈a: f(x)=g(x)}. It is HU by subset closure. The inclusion graph is internal. Any map h:d→a equalizing f,g has all its values in e. Its very same graph is a map d→e and is the unique such factor, by graph extensionality. Thus there are equalizers and hence finite limits.

## 3. Exponential universal property

Let E=b^a be the HU collection of all internal function graphs a→b. Evaluation sends the pair <k,x> to the unique y with (x,y) in graph k; this formula is first-language and gives an internal map ev:E×a→b.

For h:d×a→b, each t∈d has an internal section k_t:a→b: collect all pair codes <x,y> such that h(<t,x>)=y. It is total and single-valued and belongs to E. The graph of t↦k_t exists by collecting pair codes <t,k> with t∈d, k∈E and

    ∀x∈a ∀y [ Edge(k,x,y) ↔ ∃p (Pair(p,t,x) ∧ Edge(h,p,y)) ].

All these tests involve only first membership. The section exists as just proved; it is unique by extensionality of its graph. The resulting map λh:d→E satisfies ev(λh(t),x)=h(t,x), and any other map with this equation has the same sections and hence is equal to it. This proves the universal property, not just existence of a function-space object. The realm is Cartesian closed.

## 4. Subobject classifier

Let 0 be empty, 1={0}, two={0,1}, and terminal singleton one={1}; 0≠1. The true map one→two selects 1. Every monic map i:a→b is pointwise injective: test its cancellation property with two constant maps from a singleton selecting two hypothetical distinct preimages. Conversely pointwise injectivity implies left cancellation for all internal maps.

For any such mono collect the characteristic graph χ:b→two defined by χ(y)=1 iff ∃x Edge(i,x,y), and χ(y)=0 otherwise. It is internal and total and is unique with these pointwise properties. Its true fiber is exactly the image of i. If h:d→b satisfies χh=true, collect the factor graph k:d→a whose edge (t,x) is equivalent to ∃y(Edge(h,t,y)∧Edge(i,x,y)). Totality follows from the true-fiber condition and uniqueness from injectivity of i. It satisfies i k=h and is unique. This proves the pullback square defining the classifier; any other classifier arrow for the same mono has the same true fiber by testing with singleton maps, and since the codomain is two it is identical. Consequently the category is an elementary topos. Neither global choice, Replacement, external standardness nor first-membership Foundation is needed.

## 5. Internal von Neumann natural numbers

Let z be zero. Define Ind(z,a) to mean z∈a and every n∈a has a successor s∈a, where Succ(n,s) means ∀x(x∈s ↔ x∈n or x=n). Set N_z(n) iff every inductive a contains n. B5, in the original full first-order language, is induction from z along this relational successor on N_z.

Induct using the one full-language formula saying: n is uniform, all its members are uniform, n is transitive, n∉n, and all its members satisfy N_z. Zero has these properties. If n has them and Succ(n,s), all members of s are uniform, so s is uniform by the copy argument. Transitivity of s follows from transitivity of n and the successor equation. If s∈s, either s=n (contradicting n∈s and n∉n) or s∈n (then n∈s∈n contradicts transitivity and n∉n). All members of s are N_z by the induction hypothesis and the assumption N_z(n). Thus B5 proves these properties for all N_z objects, including in nonstandard models.

For every N_z(n), comprehension of x∈n or x=n supplies a uniform successor; it is unique by first extensionality. Any inductive object contains n, hence contains this successor, so the successor is again N_z. The first-language formula N_z(x) can therefore be collected uniformly to yield w with exactly the N_z members. It is inductive (zero belongs, and successors exist as above), least by its definition, transitive, and has only uniform members. It is HU with witness w itself. This is the internal von Neumann ω. Successor never equals zero. If Succ(n,s) and Succ(k,s), then n=k or n∈k, and k=n or k∈n. The latter mutual membership contradicts transitivity and irreflexivity of n. Thus successor is injective on ω.

## 6. Natural-number object universal property

The singleton zero map 1→ω and successor map ω→ω are internally coded. Let a be HU, b∈a and f:a→a be any internal function. A graph R is called closed if it has edge (z,b) and whenever n,s∈ω, x,y∈a, Succ(n,s), R(n,x) and f(x)=y, then R(s,y). This is a first-language property of the code R. It does not require R to be functional.

Form G⊆ω×a by collecting precisely the edges (n,x) in every closed graph. This is first-language comprehension on a HU bound (quantification over all graph codes is permitted). The relation G is itself closed. Form H⊆ω×a containing just the base edge and the successor edges generated by G, i.e. (z,b) or (s,y) with some n∈ω and x∈a satisfying Succ(n,s), G(n,x), f(x)=y. Since G is closed, H⊆G; since H⊆G and contains the base edge, H is closed as well. Therefore G⊆H by definition of G. Hence G consists exactly of those generated edges.

Induct on n using the first-language predicate “there exists exactly one x∈a with edge G(n,x), and every edge at n has that value.” At zero, the base edge exists and no successor equals zero, so its only value is b. At a successor s of n, closure supplies the edge with value f(G(n)); every edge at s must be a generated successor edge; injectivity of successor forces the predecessor to be n, the induction hypothesis fixes the old value, and functionality of f fixes the new one. This establishes totality and uniqueness on all ω, not merely the external standard numerals. Thus G is an HU function graph. It obeys G(z)=b and G(S(n))=f(G(n)). Any other internal graph with these equations is closed, so contains G; if it is a function, its equality with G follows from totality. This is precisely the natural-number object universal property (the terminal singleton point corresponds to b).

## 7. The realm is not an internal set

If a had exactly the HU objects as first-members, it would have uniform members and hence be uniform. It would also be transitive by hereditary closure. Consequently a itself would be HU with witness a. Collect b={x∈a:x∉x}; it is HU by subset closure and hence b∈a. Then b∈b iff b∉b, a contradiction. A second-extension object with exactly the HU members would be uniform by UC2, reducing to the same contradiction. Thus use a definable class of objects, not a DEST-internal set of all those objects. Externally, in a set-sized model, the category has a set of objects in the metatheory.

## Verification boundary

The formalization is standalone and uses explicit named-variable syntax. `ToposWithNNO` expresses the frozen endpoint in internal graph language. `DESTHU/Diagrams.lean` constructs a Mathlib `Category` on the subtype of HU objects with internal function graphs as arrows. It proves the identity and associativity laws, identifies monomorphisms with categorical cancellation, and verifies the universal properties in terms of equality of composites. It includes binary product and equalizer diagrams, the unique exponential transpose, the unique classifying arrow with its pullback square, and the unique recursion arrow for every global point and endomorphism. The terminal objects appearing in the classifier and NNO diagrams are proved terminal by their singleton membership equations. `DESTHU/FiniteLimits.lean` derives Mathlib `HasFiniteLimits` for that category from its terminal object, binary products and equalizers.

The endpoints assume the supplied semantic axioms. The original extended rank-frame repository is outside this package, so the formalization makes no assertion about how its definitions translate into these hypotheses.

The published description of the separate-extensionality variant gives separate extensionalities, second-extension comprehension of first-language formulas, guarded uniformity, and induction for arbitrary formulas of the language. It leaves the relational induction scheme implicit. [Description of the separate-extensionality theory](https://math.stackexchange.com/questions/3254948/can-this-simple-form-of-double-extension-set-theory-escape-inconsistency)

The inconsistency paper for Kisielewicz's weak DEST uses mixed extensionality, which equates extensions across the two relations. The scope of the present theorems follows the explicit hypotheses in `Specification.lean`. [Weak double extension set theory is inconsistent](https://hexagonmath.org/2611.00997v1)

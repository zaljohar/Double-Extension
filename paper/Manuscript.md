---
title: "Hereditarily Uniform Objects Form an Elementary Topos with a Natural-Number Object"
author: 'Zuhair Al-Johar\thanks{University of Baghdad.}'
date: "29 November 2026"
documentclass: article
fontsize: 11pt
geometry: margin=1.12in
numbersections: true
abstract: |
  We consider a first-order theory with two membership relations, separate extensionality, and comprehension into the second relation for formulas in the first relation alone. An object is uniform if its first-members and second-members coincide. The closure axiom $\mathrm{UC}_2$ then asserts that an object is uniform whenever all its second-members are uniform. The theory also includes relational induction on the internal natural numbers. An object is hereditarily uniform if it is uniform and its first-members lie in a transitive object whose first-members are uniform. We prove that the category of hereditarily uniform objects and internally coded function graphs is an elementary topos. Its natural-number object is the internal von Neumann omega, constructed from the predicate of belonging to every inductive object. Recursion is obtained by collecting the least closed relation and proving functionality by internal induction. The hereditarily uniform objects cannot be collected into a single object with exactly those members. We give a self-contained proof and describe its verification in Lean 4.
---

# Introduction

A double-membership theory allows one extension of an object to be specified by comprehension while reserving a second notion of extension for ordinary set constructions. In the theory studied here the comprehension scheme produces *second* extensions, and all categorical constructions use *first* extensions. The proof uses an axiom that transfers comprehension to first membership when every object collected is uniform. A transitive bound of uniform objects then controls repeated set constructions.

The name DEST denotes several different axiom systems in the literature [1–3]. We use the separate-extensionality formulation specified in Section 2. The distinction is material because mixed extensionality, which identifies objects by comparing extensions across the two membership relations, is a hypothesis of the inconsistency result in [3]. The present theorem is conditional on the explicitly stated theory and makes no model-existence claim.

A category is an elementary topos here if it has finite limits, exponentials, and a subobject classifier [4]. We use the natural-number-object property for triples consisting of an object, a global point, and an endomorphism. Both the morphisms and the witnessing universal arrows are internally coded. In a set-sized model the category is an ordinary category in the metatheory, even though its object predicate does not define an internal set.

# Language and hypotheses

Let $M$ be a nonempty domain with equality and binary relations $\in$ and $\in_2$. Unless indicated otherwise, all membership, subsets, transitivity, and graph coding use $\in$. Quantifiers in object-language formulas range over $M$. We work in classical logic. Write
$$
U(a) \iff \forall x\,(x\in a\leftrightarrow x\in_2 a),
\qquad
a\subseteq b \iff \forall x\,(x\in a\to x\in b).
$$
Write $\operatorname{Tr}(t)$ for $\forall x,y\,(x\in y\land y\in t\to x\in t)$. Define
$$
\operatorname{HU}(a) \iff U(a)\land
\exists t\bigl(\operatorname{Tr}(t)\land
                 (\forall x\,(x\in t\to U(x)))\land a\subseteq t\bigr).
$$
The witness $t$ bounds the members of $a$ by inclusion.

A *first-language formula* uses equality and $\in$ as its atomic predicates. The full language additionally permits $\in_2$. Falsity, negation, conjunction, disjunction, implication, biconditional, and the two quantifiers have their usual classical semantics. Parameter variables are allowed in either language. More explicitly, name the variables $v_i$ for $i\in\mathbb N$. An assignment $\sigma$ maps variable indices to elements of $M$. Evaluation of a quantifier binding $v_i$ uses $\sigma[i\mapsto x]$ in its scope. Index zero is the distinguished argument in the schemes below. This convention permits shadowing, and whether an occurrence is free is determined by its lexical scope. Write $\varphi(x)$ for evaluation under $\sigma[0\mapsto x]$ with the other parameters fixed. An induction on the formula shows that evaluation of a first-language formula is independent of $\in_2$. The atomic cases use only equality, $\in$, or falsity, the connectives preserve independence, and the quantifiers apply the induction hypothesis to every updated assignment.

The fragment called $\mathrm{Core}$ comprises the following axioms and schemes.

1. **Separate extensionalities.** For each $R\in\{\in,\in_2\}$, objects $a,b$ with $\forall x\,(x\,R\,a\leftrightarrow x\,R\,b)$ satisfy $a=b$.
2. **First-language comprehension.** For each first-language formula $\varphi$ and parameter assignment there is an object $c$ such that $\forall x\,(x\in_2 c\leftrightarrow\varphi(x))$.
3. **Relational induction (B5).** Define
   $$
   \begin{aligned}
   Z(z)&\iff \forall x\,\neg(x\in z),\\
   S(n,s)&\iff \forall x\,(x\in s\leftrightarrow (x\in n\lor x=n)),\\
   I_z(a)&\iff z\in a\land
        \forall n\in a\,\exists s\in a\, S(n,s),\\
   N_z(n)&\iff \forall a\,(I_z(a)\to n\in a).
   \end{aligned}
   $$
   For each *full-language* formula $\psi$ with parameters and each $z$ with $Z(z)$, suppose $\psi(z)$ holds and $N_z(n)\land S(n,s)\land\psi(n)$ implies $\psi(s)$ for all $n,s$. Then $\psi(n)$ holds for every $n$ with $N_z(n)$. The scheme permits a relational successor. It does not presuppose a total successor operation or an object collecting the $N_z$ elements.
4. **Uniformity closure ($\mathrm{UC}_2$).** For every $a$, if $\forall x\,(x\in_2 a\to U(x))$, then $U(a)$.

The formalized full extension adds the following three principles to $\mathrm{Core}$. The *guarded uniformity scheme* says that if $\varphi$ is first-language and all its free parameters other than the distinguished argument are uniform, then an object $c$ with $\forall x\,(x\in_2 c\leftrightarrow\varphi(x))$ and $c\notin_2 c$ is uniform. The axiom $U(V)$ asserts the existence of a uniform object $v$ with $x\in v$ for every $x$. The axiom UP says that for each uniform $a$ there exists a uniform $p$ satisfying $x\in p\leftrightarrow x\subseteq a$ for every $x$. The proof below uses $\mathrm{Core}$ alone.

**Main theorem.** Let $M$ satisfy $\mathrm{Core}$. The hereditarily uniform objects and the internally coded total function graphs between them form an elementary topos. If $z$ is the first-empty object, there is an HU object $\omega$ with precisely the $N_z$ elements. With the global point selecting $z$ and the successor induced by $S$, this $\omega$ is a natural-number object. There is no object with exactly the HU objects as its first-members, and there is none with exactly those second-members.

# Uniform collection and graph coding

## Collection and closure

**Uniform collection.** If $\varphi$ is first-language and every $x$ satisfying it is uniform, comprehension gives $c$ with $x\in_2 c\leftrightarrow\varphi(x)$. $\mathrm{UC}_2$ yields $U(c)$, hence $x\in c\leftrightarrow\varphi(x)$. In particular, if all first-members of $a$ are uniform, apply uniform collection to $x\in a$. First extensionality identifies the resulting object with $a$, proving $U(a)$. This application permits arbitrary parameters, including $a$ itself.

If $a$ is HU with witness $t$ and $x\in a$, then $x\in t$. Thus $x$ is uniform, and transitivity of $t$ gives $x\subseteq t$. So $x$ is HU. If $b\subseteq a$, all members of $b$ are uniform by this result, so $b$ is uniform by the copy argument. Since $b\subseteq t$, it too is HU. Applying uniform collection to falsity gives $z$ with $Z(z)$. It is HU with witness $z$, and first extensionality makes it unique.

If all members of $a$ are uniform, every first-subset of $a$ has uniform members and is uniform. Uniform collection applied to $x\subseteq a$ produces a powerset $P(a)$. If $a$ is HU with witness $t$, then $P(t)$ exists and has uniform members. It is transitive. Indeed, if $x\in y\in P(t)$, then $y\subseteq t$, so $x\in t$ and $x\subseteq t$ by transitivity. Hence $x\in P(t)$. Also $P(a)\subseteq P(t)$, so $P(t)$ witnesses that $P(a)$ is HU.

For two HU objects $a,b$, collect the union $t$ of their witnessing objects by the disjunction of the two membership formulas. This is a transitive object with uniform members and $a,b\subseteq t$. It is HU with witness itself by the copy argument. Collect $\{a,b\}$ using the predicate $x=a\lor x=b$. Since both $a$ and $b$ lie in $P(t)$, the pair is a subset of $P(t)$ and is HU. This also gives singletons.

## Pairs, products, and maps

Let $D(p,x,y)$ abbreviate $\forall u\,(u\in p\leftrightarrow (u=x\lor u=y))$. Let $K(p,x,y)$ abbreviate
$$
\exists s,t\,(D(s,x,x)\land D(t,x,y)\land D(p,s,t)).
$$
Thus $p$ is a Kuratowski code for $(x,y)$. Each code exists when $x,y$ are HU, by the preceding closure, and is unique by first extensionality. To recover the coordinates, suppose $K(p,x,y)$ and $K(p,u,v)$. Every member of $p$ contains $x$, and one member is $\{u\}$, so $x=u$. The union of the members of $p$ has membership predicate $w=x\lor w=y$, and also $w=x\lor w=v$. Consequently $y=x$ or $y=v$, and $v=x$ or $v=y$. These disjunctions imply $y=v$. This argument needs no well-foundedness.

For HU $a,b$, use a common witness $t$ as above. For $x\in a$ and $y\in b$, the two members of $\langle x,y\rangle$ are subsets of $t$, hence the code belongs to $P(P(t))$. The first-language formula $\exists x\in a\,\exists y\in b\,K(p,x,y)$ therefore collects an HU subset of this bound. Call it $a\times b$.

Define the edge predicate
$$
E_g(x,y)\iff \exists p\,(p\in g\land K(p,x,y)).
$$
A graph code $g$ is a map from $a$ to $b$ if all its members are codes of pairs in $a\times b$, each $x\in a$ has an edge to some $y\in b$, and $E_g(x,y)\land E_g(x,y')$ implies $y=y'$. This predicate is first-language. Coordinate recovery shows that every edge of a map is bounded by its indicated domain and codomain. When $a,b$ are HU, such a graph is HU by subset closure. The formal hom type includes both this map predicate and hereditary uniformity of the graph code.

Two maps with the same edges have the same graph code. For each member of either graph, use its pair representation to find a member of the other graph with the same coordinates. Pair-code uniqueness and first extensionality give equality. Moreover, if two maps have the same domain and the edges of the first are contained in those of the second, totality of the first and functionality of the second give the reverse containment. We use the notation $g(x)=y$ for $E_g(x,y)$ when $g$ is a map and $x\in a$.

**Graph collection.** Given HU objects $a,b$ and a first-language formula $R(x,y)$ with parameters, collect those $p$ satisfying
$$
\exists x\in a\,\exists y\in b\,(K(p,x,y)\land R(x,y)).
$$
The resulting graph is HU by the product bound. Its edges are exactly the pairs $x\in a$, $y\in b$ satisfying $R(x,y)$. If $R$ is total and single-valued on these bounds, the graph is a map and is unique by edge extensionality. In particular, bounds in the displayed rule are part of the formula being collected. All applications below use the displayed predicates or their stated first-language abbreviations, which expand to formulas in equality and $\in$.

# Category structure and finite limits

Let $\mathcal H$ have HU objects as objects and HU map codes as arrows. The identity on $a$ is obtained by graph collection with $R(x,y)$ given by $x=y$. For $f:a\to b$ and $g:b\to c$, graph collection gives the composite with the edge formula
$$
E_{g\circ f}(x,z)\iff
\exists y\in b\,(E_f(x,y)\land E_g(y,z)).
$$
Domain and codomain bounds follow from the two edges. Totality and functionality follow successively from those of $f$ and $g$. The identity formulas give the unit laws by edge extensionality. For three maps, both bracketings have an edge exactly when there are two intermediate values linked by the three successive edges. Edge extensionality proves associativity.

For any singleton $\{u\}$ with $u$ HU, the graph selecting $u$ at every argument exists by graph collection with $R(x,y)$ given by $y=u$. Every map into that singleton has the same values, so it is terminal. In particular, $\{z\}$ is terminal.

For $a\times b$ use graph collection to define the first projection by $\exists y\in b\,K(p,x,y)$ and the second by $\exists x\in a\,K(p,x,y)$. The description of the product gives totality, and coordinate recovery gives functionality. Given $f:d\to a$ and $g:d\to b$, use the formula
$$
\exists x,y\,(E_f(t,x)\land E_g(t,y)\land K(p,x,y))
$$
to collect the graph from $d$ to $a\times b$. This map is total by existence of pair codes and single-valued by their uniqueness. The two composites with the projections are $f$ and $g$. Any map with these composites gives a pair code with the same coordinates at every argument and hence equals the constructed map.

For $f,g:a\to b$, collect
$$
e=\{x\in a:\exists y\,(E_f(x,y)\land E_g(x,y))\}.
$$
It is HU by subset closure. The inclusion $i:e\to a$ is given by graph collection with the equality predicate and satisfies $f\circ i=g\circ i$. For any $h:d\to a$ with $f\circ h=g\circ h$, both arrows $f,g$ agree at every value of $h$. The graph of $h$ therefore satisfies the map predicate from $d$ to $e$. With that typing it factors $h$ through $i$. Any other factor has the same values, since $i$ is inclusion, so this is an equalizer.

For completeness, terminal objects and binary products yield all finite products. For a diagram $F$ on a finite category, take the product of its objects $Fj$, and a second product with one factor $Fk$ for each diagram arrow $u:j\to k$. Two arrows from the first product to the second are specified at $u$ by $F(u)$ composed with projection to $Fj$, and by projection to $Fk$, respectively. Their equalizer imposes precisely all cone equations. Factorization through the two product universal properties and the equalizer gives a unique arrow from each cone. Thus $\mathcal H$ has finite limits.

# Exponentials

For HU $a,b$, the first-language map predicate from $a$ to $b$ defines a collection of objects all belonging to $P(a\times b)$. Collecting it gives an HU object $e$ with exactly those members. Define evaluation $\mathrm{ev}:e\times a\to b$ by graph collection on
$$
\exists k,x\,(K(p,k,x)\land E_k(x,y)).
$$
The product guarantees coordinates $k\in e$ and $x\in a$, and coordinate recovery and functionality of $k$ give a unique value $y\in b$.

Fix $h:d\times a\to b$. For a given $t\in d$, collect the section graph $k_t$ from $a$ to $b$ using
$$
\exists p\,(K(p,t,x)\land E_h(p,y)).
$$
Pair-code existence and uniqueness and the map property of $h$ show that this formula gives a total, single-valued relation on the bounds. Thus $k_t\in e$. Now apply graph collection to $d,e$ with
$$
\forall x\in a\,\forall y\,
\bigl(E_k(x,y)\leftrightarrow
       \exists p\,(K(p,t,x)\land E_h(p,y))\bigr).
$$
The section just constructed witnesses totality. If two members of $e$ satisfy this formula at $t$, their edges agree at every $x\in a$ and there are no edges outside $a$, so they are equal. This gives $\lambda h:d\to e$.

The product map $\lambda h\times\mathrm{id}_a$ sends $\langle t,x\rangle$ to $\langle k_t,x\rangle$. Evaluation after this map has the same values as $h$, by the section formula. If $j:d\to e$ satisfies the same evaluation equation, then $j(t)$ has precisely the edges of $k_t$ for each $t\in d$, so $j=\lambda h$. This proves the exponential universal property for every $d$. These constructions include empty domains, since all totality and edge conditions are restricted to the stated membership bounds.

# Subobject classifier

A map $i:a\to b$ is monic precisely when $E_i(x,y)\land E_i(x',y)$ implies $x=x'$. Such injectivity gives cancellation by comparison of values and graph extensionality. Conversely, if two arguments give the same value, the constant maps from a singleton picking those arguments have equal composites with $i$. Monicity makes the constant maps equal, so their chosen arguments coincide.

Let $o=\{z\}$, $2=\{z,o\}$, and $1_o=\{o\}$. The objects are HU, and $z\ne o$ because $z\in o$ and $z\notin z$. Let $\mathsf{true}:1_o\to 2$ be the constant map with value $o$. For a mono $i:a\to b$, let $J(y)$ abbreviate $\exists x\,E_i(x,y)$. Graph collection with
$$
(J(y)\land v=o)\lor(\neg J(y)\land v=z)
$$
defines $\chi_i:b\to 2$. Classical logic and the two cases give a total, single-valued map. Its true fiber is the image of $i$. In particular $\chi_i\circ i=\mathsf{true}\circ {!}_a$, where $!_a:a\to 1_o$ is the terminal map.

Suppose $h:d\to b$ satisfies $\chi_i\circ h=\mathsf{true}\circ {!}_d$. Every value of $h$ then lies in the image of $i$. The first-language formula $\exists y\,(E_h(t,y)\land E_i(x,y))$ yields a factor $k:d\to a$. Its totality follows from the image condition and its functionality from that of $h$ and injectivity of $i$. It satisfies $i\circ k=h$, and the other triangle commutes because $1_o$ is terminal. Any other such factor agrees pointwise by injectivity. This proves the pullback property.

If $q:b\to 2$ also makes the square a pullback, its value on the image of $i$ is $o$ by commutativity. Conversely, if $q(y)=o$, the constant map from $1_o$ to $b$ selecting $y$ fits into the pullback cone. Its factor through $a$ gives, by evaluation at $o\in 1_o$, a preimage of $y$. Thus $q$ has the same true fiber as $\chi_i$. Since there are exactly two possible values, $q=\chi_i$. This establishes a subobject classifier. Together with finite limits and exponentials it proves the topos assertion.

# The internal von Neumann omega

Let $z$ be the first-empty object. Use B5 on the full-language formula
$$
\begin{aligned}
Q(n)\iff {}& U(n)\land (\forall y\in n\,U(y))
   \land \operatorname{Tr}(n)\\
 &{}\land n\notin n\land(\forall y\in n\,N_z(y)).
\end{aligned}
$$
It holds at $z$ by emptiness and uniformity. Suppose $N_z(n)$, $Q(n)$, and $S(n,s)$. Each member of $s$ is either $n$ or a member of $n$, so all members of $s$ are uniform and satisfy $N_z$. The copy argument makes $s$ uniform. Transitivity follows because a member of a member of $s$ belongs to $n$, either directly or by transitivity of $n$. Also $n\in s$. If $s\in s$, the successor formula gives two cases. If $s=n$ then $n\in n$. If $s\in n$ then $n\in s\in n$, again yielding $n\in n$ by transitivity. Both contradict $Q(n)$. This proves the induction step, so $Q(n)$ holds for all $N_z(n)$.

For each $n$ with $N_z(n)$, the first-language formula $x\in n\lor x=n$ has only uniform solutions, so uniform collection yields a successor $s$. It is unique by first extensionality. Every inductive object contains $n$ and some successor of $n$, which must be $s$. Hence $N_z(s)$. Since $N_z$ is itself first-language and all its solutions are uniform, collect $\omega$ with $n\in\omega\leftrightarrow N_z(n)$. Its members are uniform. They are transitive as a collection, since $y\in n\in\omega$ implies $N_z(y)$ by $Q(n)$. Thus $\omega$ is HU with witness $\omega$. It contains $z$, since every inductive object does, and it is closed under successor by the construction. It is consequently the least inductive object, with precisely the membership condition in the main theorem.

No successor can equal $z$ since $n\in s$ whenever $S(n,s)$. If $n,k\in\omega$ have a common successor, $n\in k$ or $n=k$, and $k\in n$ or $k=n$. If neither equality holds, transitivity of $n$ gives $n\in n$, which $Q(n)$ excludes. Successor is therefore injective on $\omega$. Graph collection gives the successor arrow $s_\omega:\omega\to\omega$ using $S$. It also gives $0_\omega:\{z\}\to\omega$ with constant value $z$.

# The recursion universal property

Fix an HU object $a$, a member $b\in a$, and a map $f:a\to a$. For a code $r$ call $C(r)$ the first-language condition
$$
\begin{aligned}
 C(r)\iff {}& E_r(z,b)\;\land\\
 &\forall n,s\in\omega\,\forall x,y\in a\,
 \bigl(S(n,s)\land E_r(n,x)\land E_f(x,y)
       \to E_r(s,y)\bigr).
\end{aligned}
$$
The quantifier over codes below ranges over all objects. In particular $C(r)$ imposes no domain, codomain, or single-valuedness restriction on $r$, apart from the displayed bounds on its closure condition.

Apply graph collection on $\omega,a$ with the formula $\forall r\,(C(r)\to E_r(n,x))$. Denote the resulting graph by $G$. Every closed code has the base edge, so $G$ has it too. If $G$ has an edge from $n$ to $x$ and the bounded successor clause applies, all closed codes contain that edge and thus its successor edge. The successor edge consequently belongs to $G$. Hence $C(G)$.

For a sharper description, collect a graph $H$ on the same bounds with edges satisfying the formula
$$
(n=z\land x=b)\lor
\exists k\in\omega\,\exists u\in a\,
  \bigl(S(k,n)\land E_G(k,u)\land E_f(u,x)\bigr).
$$
Closure of $G$ gives $E_H\subseteq E_G$. This inclusion and the definition of $H$ give $C(H)$: a successor consequence of an $H$-edge is among the consequences generated from $G$. Since $H$ is closed, the defining condition of $G$ gives $E_G\subseteq E_H$. Thus, on its bounds, $G$ consists exactly of the base edge and the successor edges generated from itself. Both collections used concrete first-language formulas and have the HU product bound. Their construction does not presuppose any recursion theorem.

Apply B5 again, with the first-language formula
$$
\exists x\in a\,(E_G(n,x)\land
                  \forall y\,(E_G(n,y)\to y=x)).
$$
At $z$ the only possible edge is the base edge because no successor equals $z$. Suppose the formula holds at $n$ with $N_z(n)$ and $S(n,s)$. Then $s\in\omega$. From the unique value $x$ at $n$, closure gives the edge with value $f(x)$ at $s$. Every edge at $s$ is generated from a predecessor because $s\ne z$. Injectivity of successor forces that predecessor to be $n$, uniqueness at $n$ fixes its value to be $x$, and functionality of $f$ fixes the value at $s$. Induction establishes existence and uniqueness of the value at every member of $\omega$. Since $G$ is a bounded graph, it is a map $g:\omega\to a$.

The condition $C(G)$ gives $g(z)=b$ and $g(s_\omega(n))=f(g(n))$. For any other graph of a map satisfying these equations, its code is closed and hence contains the edges of $G$. Totality and functionality then give equality of graph codes. Finally, each global point $p:\{z\}\to a$ corresponds to its unique value $p(z)$. Substituting $b=p(z)$, the two equations are exactly
$$
 g\circ 0_\omega=p,
 \qquad
 g\circ s_\omega=f\circ g.
$$
This establishes existence and uniqueness for every global point and endomorphism. The induction arguments range over the internal $N_z$ predicate throughout. No identification of its elements with external standard numerals is needed.

# The internal size of the collection of objects

Suppose $a$ has precisely the HU objects as first-members. These members are uniform, so $a$ is uniform. Closure of HU under first membership implies that $a$ is transitive. It follows that $a$ is HU with witness itself. Collect the first-language Russell subset $b=\{x\in a:x\notin x\}$. Its defining predicate ranges over uniform elements of $a$, so it can be collected by uniform collection. It is HU by subset closure, hence $b\in a$. Consequently $b\in b$ if and only if $b\notin b$, a contradiction. If an object has precisely the HU objects as second-members, $\mathrm{UC}_2$ makes it uniform and gives the same contradiction in first membership.

# Lean formalization and verification

The formal development [5] uses two relations on an arbitrary nonempty Lean type. The frozen endpoints `DESTHU.core_topos` and `DESTHU.extension_topos` quantify over `X : Type` with `Nonempty X`. The supporting lemmas are universe-polymorphic. Each endpoint concludes the conjunction of `ToposWithNNO` and the nonexistence of a first-membership object collecting exactly the HU objects. The second-membership version of the size result is the immediate mathematical corollary obtained by $\mathrm{UC}_2$.

| Source | Formal content |
|:---|:---|
| `Specification.lean` | Named-variable semantics, the axiom schemes, and the graph-based endpoint |
| `Instances.lean`, `LanguageAudit.lean` | Generated formula codes and interpretation lemmas, including the two induction instances and first-language independence |
| `Closure.lean`, `Graphs.lean` | Uniform collection, closure, pair coding, graph extensionality, and the basic graph constructions |
| `Topos.lean`, `NNO.lean` | Exponentials, classifiers, internal omega, and unique recursion |
| `Diagrams.lean`, `FiniteLimits.lean` | Mathlib category structure on the graph codes, commuting diagrams, and `HasFiniteLimits` |
| `Solution.lean` | The two frozen endpoints |

The graph specifications record the witnesses by bounded edge equivalences. The diagrammatic proofs relate these equivalences to composition of the same graph codes. In particular, the classifier proof establishes uniqueness of the arrow defined by the pullback condition, and the recursion proof gives the two equations for arbitrary arrows from the terminal singleton. The finite-limit theorem applies Mathlib’s finite-products-and-equalizers criterion in this category. The exponential and classifier properties are stated through their explicit diagrams.

The supplied evidence records Lean 4.36.0 with Mathlib v4.36.0, pinned to revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Standard verification at trust level zero, all five locks, and all seven audit stages passed. Comparator matched the two frozen statements, enforced the allowed axiom list, and ran with Bubblewrap isolation. The focused export was also checked with the recorded independent checker invocations. The solution and diagrammatic proofs use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` and contain no admitted proofs. The frozen challenge module serves as a statement fixture. The audit stages check the recorded source hashes, the reproduced formula fixtures, and the designated dependency reports. These checks concern the theory and constructions defined in the archive. A correspondence with a separate rank-frame development would require a translation from its own definitions.

**Reproduction.** With the archive’s pinned Lean toolchain and Lake manifest, run `lake build Solution` followed by `bash scripts/five-lock.sh` in an environment that supports Comparator’s Bubblewrap setup. The evidence archive contains the proof exports, logs, the axiom audit, and source and tool hashes.

# Declaration of AI assistance

OpenAI ChatGPT, acting as Codex, assisted with repair and verification of the Lean repository and drafted this manuscript from the verified source and verification records. The assistant helped translate graph-based Lean statements into ordinary mathematical exposition and produced the Markdown, TeX, and PDF. The AI system is a tool and is not an author. Responsibility for checking the manuscript, its interpretation of the formalization, and any submitted version rests with the named author.

# References

1. A. Kisielewicz, “Double extension set theory,” *Reports on Mathematical Logic* **23** (1989), 81–89.
2. M. R. Holmes, “The structure of the ordinals and the interpretation of ZF in double extension set theory,” *Studia Logica* **79** (2005), 317–355.
3. P. Zhang, “Weak double extension set theory is inconsistent,” Hexagon preprint 2611.00997v1 (2026). [Preprint](https://hexagonmath.org/2611.00997v1).
4. S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*, Springer, 1992.
5. Z. Al-Johar, *DEST HU Topos NNO*, Lean 4 source and verification evidence, accompanying archives (2026).

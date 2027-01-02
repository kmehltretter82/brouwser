# Equality that grows with the world

[Sound.lean](../Brouwser/IZF/Sound.lean) interprets the existing calculus
in constant-domain Kripke frames. A frame gives each world an equivalence
relation on objects. Equivalence persists along accessibility, and replacing
either argument of membership by an equivalent object preserves membership.
Implication and universal quantification test every accessible world.

`Sat.mono` proves persistence. `satRen` handles syntactic renaming and
`satCongr` proves invariance under pointwise equivalence of assignments.
In the implication and universal cases, agreement at the current world
implies agreement at each future world. This gives substitution for
arbitrary formulas, including those with quantifiers. `Derives.sound` and
`check_sound` cover all deduction rules and the executable checker under
the selected theory's model hypothesis.

Existing frame definitions must now provide `eq`, `equiv`, `persistEq`
and `memCongr`. Fixed identity is a special case. For example, the
[`growing` test frame](../BrouwserTests/IZF.lean) sets `eq _ := Eq`,
uses reflexivity, symmetry and transitivity of Lean equality, and
has `persistEq _ := id`. For general membership, prove `memCongr`
by substituting both equalities.

## A two-world example

[TwoWorlds.lean](../Brouwser/IZF/TwoWorlds.lean) gives an explicit frame
with a root and a final world. An object is a well-founded tree whose children
are indexed by a small type. Each child has a persistent visibility condition.
Two trees are equal at a world when their visible children match up to
equality, in both directions, there and at all later worlds. Membership asks
for an equal visible child.

Consider two trees with the same single child, the empty tree.

| World | Child in `now` | Child in `later` | Equality forced | Negation of equality forced |
| --- | --- | --- | --- | --- |
| Root | Visible | Hidden | No | No |
| Final | Visible | Visible | Yes | No |

At the root, the visible child has no match. At the final world it does.
This rules out forcing the negation at the root. Since disjunction needs a
disjunct at the current world, `refute_em` refutes the closed formula
$∀ x\,∀ y\,(x=y ∨ ¬(x=y))$ at the root. The argument in
[Reflection.lean](../BrouwserTests/Reflection.lean) depends on taking
equality at the later world back to the root. This step fails here.

## Axioms and assumptions

`TwoWorlds.model` proves `Models .izf frame` given **Selection** in
the metatheory. For any small index type and any total relation from its
indices to trees, Selection provides a function choosing one related tree
per index. Only the proof of Collection takes this premise. It is an
explicit argument in Lean and does not change the axioms a certificate can use.

| Axiom | Interpretation |
| --- | --- |
| Extensionality | Apply membership equivalence at every future world to the visible children themselves. |
| Empty Set and Pairing | Use no children, or two always-visible children. |
| Union | Index grandchildren by pairs of indices and require visibility at both levels. |
| Powerset | Enumerate assignments of persistent visibility conditions to the original indices. Intersect each with the original visibility. A subset is represented by testing membership of each child in that subset. |
| Infinity | Use a tree of finite von Neumann ordinals. The successor adds its predecessor as a child. |
| Separation | Restrict visibility by forcing the predicate. Persistence and substitution make this well defined. |
| Collection | Index the choices by accessible world and visible child. Include every selected witness in one tree. This also covers children that first appear later. |
| Set Induction | Recurse on the immediate subtrees and use substitution for equivalent representatives. |

With this same premise, `not_derivable` excludes an IZF derivation of the
displayed formula and `no_certificate` excludes a successful check of it.
[Growing.lean in the test suite](../BrouwserTests/Growing.lean) audits the
Lean dependencies of these results. The model covers plain IZF. Validating
WC-N in a nonclassical model and a realizability interpretation remain open.
The syntactic guarantee `check_derives` is unchanged.

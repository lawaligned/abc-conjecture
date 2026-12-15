# abc-conjecture

This is a deobfuscated version of the Lean 4 proof of the abc conjecture by Levent Alpöge, originally posted at https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html.

The declaration and module names were reconstructed automatically from the obfuscated source, so many of them are still generic. A few files needed small fixes where the renaming caused name clashes or parse errors; the mathematical content is unchanged.

The main statement is in `src/Statements/AbcInequalityRationals.lean`. To build: `lake exe cache get && lake build`. The full project builds with Lean 4.34.1, and `#print axioms` on each main result shows only `propext`, `Classical.choice` and `Quot.sound`.

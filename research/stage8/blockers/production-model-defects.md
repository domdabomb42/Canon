# Production-model defects reported by Stage 8

## PMD-8-001: zero-ballot Book I election can elect the older candidate

**Status:** confirmed behavior of the current formal model; legal significance
unreviewed.

The existing `research/book1/proofs/ResearchWitnesses.lean` constructs an
`ElectionCase` with three members present and empty ballots for the first,
second, and third scrutiny. Its theorem
`zero_ballots_select_older_in_current_canon119_model` proves that the older
candidate satisfies `ElectedByCanon119n1`. The route is the `thirdTieOlder`
constructor in `CanonLaw/Stage4/CollegialVoting.lean`, whose assumptions in
the fixture permit a zero-vote tie and do not require a positive number of
votes in the third ballot.

This is a counterexample to an intuitive “some supporting vote is required”
expectation in the formal model. Stage 8 does not decide whether that
expectation follows from the canon or whether the three-scrutiny formalization
intentionally allows this edge case. The issue is reported for review; no
production Lean module was changed.

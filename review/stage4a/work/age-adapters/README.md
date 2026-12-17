# Stage 4B0 age adapter candidate

This is a new review-only module, based on the actual Stage 3 interface export. It is intentionally not placed in production or marked approved. `lake env lean` must compile it locally before any registry binding is accepted. The proposed module name assumes later installation as `CanonLaw/Stage4/AgeAdapters.lean`; the initial probe is compiled directly from the review folder.

The age relation is indexed by the supplied model, person and instant and preserves missing age. It does not validate calendar arithmetic or certify a source version. The presumption is a trigger only. The existing AgeCase reason Boolean is deliberately unused. The c97/c99 shared non-self-responsibility judgment, c99 reason evidence, and c98 domain judgments remain unbound.

The proof statements include uniqueness, exclusivity, exhaustivity given known age, missing-age behavior, and boundary probes conditional on a coherent age assignment. Concrete model fixtures and the repository's actual validator remain pending. No human review flags have been changed. No Lean compiler is available in the generating environment.

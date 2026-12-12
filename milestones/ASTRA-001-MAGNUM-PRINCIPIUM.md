# ASTRA-001.3.1: restore the missing canon 838 instrument

The next dependency-ready source-expansion task after `d1dd6f4` identified an omission in the amendment catalogue: *Magnum Principium*. The Code index's 47 discovery links were all mapped, but that index was not an exhaustive instrument inventory.

The [official Latin instrument](https://www.vatican.va/content/francesco/la/apost_letters/documents/papa-francesco-lettera-ap_20170903_magnum-principium.html) and [official English witness](https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio_20170903_magnum-principium.html) are now pinned by byte hash. They supply a four-paragraph restatement of canon 838, including the changed paragraphs 2 and 3. Both closing provisions expressly specify 1 October 2017 as the effective date. The signature date of 3 September is recorded separately; a separate promulgation date is not inferred.

The provision registry adds one version with two witnesses and source spans for the dated effect statement. Independent fixtures verify the day before and the day of the recorded effect, and two generated Lean theorems check those expectations over the actual registry data. The earlier web variants remain preserved, while their unestablished temporal history remains outside the dated registry.

The catalogue now has 13 reviewed instruments affecting 145 distinct canon IDs. The provision registry contains 14 versions and 26 witnesses across 13 canons. Those are edition-evidence counts. The semantic registry still contains only the two partial canon 97 fragments, and no legal inconsistency has been proved. The resolved catalogue omission is preserved in `data/findings/reviews.json` and in the archived reviews of `results/findings_registry.json`.

`ASTRA-001.3.2` continues the source work: missing publication-date evidence, predecessor witnesses, remaining provision mappings, systematic instrument discovery and the scope of the 2026 material beside canon 699. This addition does not certify a complete legislative snapshot.

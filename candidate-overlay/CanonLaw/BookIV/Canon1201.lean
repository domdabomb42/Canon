import Std

namespace CanonLaw.BookIV.Canon1201

/- Canon 1201: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: oath does not reinforce harmful act. -/
def oathNonReinforcement (actDirectlyHarmsOthersOrPublicGoodOrSalvation : Bool) : Bool :=
  actDirectlyHarmsOthersOrPublicGoodOrSalvation

/-- p1: Nature and conditions follow attached act. -/
def promissoryOathFollowsAct (promissoryOathAttachedToAct : Bool) : Bool :=
  promissoryOathAttachedToAct

end CanonLaw.BookIV.Canon1201

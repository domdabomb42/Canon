import Std

namespace CanonLaw.BookII.Canon672

/- Canon 672: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- c.279 §2 applies; editorial cross-reference issues not resolved. -/
def clericFormationRuleApplies (religiousCleric : Bool) : Bool :=
  religiousCleric

/-- Listed cc.277, 285, 286, 287, 289 apply to religious members; c.279 §2 additionally to religious clerics. -/
def religiousCommonClericNormsApply (religiousMember : Bool) : Bool :=
  religiousMember

end CanonLaw.BookII.Canon672

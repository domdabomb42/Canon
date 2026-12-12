import Std

namespace CanonLaw.BookVII.Canon1438

/- Canon 1438: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: ordinary appeal to metropolitan tribunal. -/
def ordinaryMetropolitanAppealRoute (suffraganTribunal : Bool) (noSpecialForumException : Bool) : Bool :=
  (suffraganTribunal && noSpecialForumException)

/-- Sufficient local test: fixing noSpecialForumException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMetropolitanAppealRoute_blocked (suffraganTribunal : Bool) :
    ordinaryMetropolitanAppealRoute suffraganTribunal false = false := by
  cases suffraganTribunal <;> decide

/-- Appeal to designated tribunal approved by See. -/
def metropolitanFirstInstanceAppeal (metropolitanFirstInstance : Bool) (stableDesignation : Bool) (seeApproval : Bool) (noRotaException : Bool) : Bool :=
  (metropolitanFirstInstance && stableDesignation && seeApproval && noRotaException)

/-- Sufficient local test: fixing noRotaException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanFirstInstanceAppeal_blocked (metropolitanFirstInstance : Bool) (stableDesignation : Bool) (seeApproval : Bool) :
    metropolitanFirstInstanceAppeal metropolitanFirstInstance stableDesignation seeApproval false = false := by
  cases metropolitanFirstInstance <;> cases stableDesignation <;> cases seeApproval <;> decide

/-- Two distinct religious second-instance forums. -/
def religiousAppealRoute (provincialSuperior : Bool) (supremeModeratorForum : Bool) (localAbbot : Bool) (congregationAbbotForum : Bool) (noRotaException : Bool) : Bool :=
  (noRotaException && ((provincialSuperior && supremeModeratorForum) || (localAbbot && congregationAbbotForum)))

/-- Sufficient local test: fixing noRotaException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousAppealRoute_blocked (provincialSuperior : Bool) (supremeModeratorForum : Bool) (localAbbot : Bool) (congregationAbbotForum : Bool) :
    religiousAppealRoute provincialSuperior supremeModeratorForum localAbbot congregationAbbotForum false = false := by
  cases provincialSuperior <;> cases supremeModeratorForum <;> cases localAbbot <;> cases congregationAbbotForum <;> decide

/-- Sufficient local test: fixing localAbbot = true, congregationAbbotForum = true, noRotaException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousAppealRoute_sufficient (provincialSuperior : Bool) (supremeModeratorForum : Bool) :
    religiousAppealRoute provincialSuperior supremeModeratorForum true true true = true := by
  cases provincialSuperior <;> cases supremeModeratorForum <;> decide

end CanonLaw.BookVII.Canon1438

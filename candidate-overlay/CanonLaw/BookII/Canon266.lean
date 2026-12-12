import Std

namespace CanonLaw.BookII.Canon266

/- Canon 266: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: reception of diaconate makes cleric; specific incardination route separately determined. -/
def diaconateCleric (receivedDiaconate : Bool) : Bool :=
  receivedDiaconate

/-- [p1] Ordination-linked route, subject to special routes. -/
def particularChurchIncardinationRoute (receivesDiaconate : Bool) (advancedForParticularChurchOrPrelature : Bool) : Bool :=
  (receivesDiaconate && advancedForParticularChurchOrPrelature)

/-- Sufficient local test: fixing advancedForParticularChurchOrPrelature = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularChurchIncardinationRoute_blocked (receivesDiaconate : Bool) :
    particularChurchIncardinationRoute receivesDiaconate false = false := by
  cases receivesDiaconate <;> decide

/-- [p2] Society-specific exception not extended to religious. -/
def instituteIncardinationRoute (receivesDiaconate : Bool) (perpetuallyProfessedReligious : Bool) (definitiveClericalSocietyMember : Bool) (societyConstitutionOtherwise : Bool) : Bool :=
  (receivesDiaconate && (perpetuallyProfessedReligious || (definitiveClericalSocietyMember && (!societyConstitutionOtherwise))))

/-- Sufficient local test: fixing receivesDiaconate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteIncardinationRoute_blocked (perpetuallyProfessedReligious : Bool) (definitiveClericalSocietyMember : Bool) (societyConstitutionOtherwise : Bool) :
    instituteIncardinationRoute false perpetuallyProfessedReligious definitiveClericalSocietyMember societyConstitutionOtherwise = false := by
  cases perpetuallyProfessedReligious <;> cases definitiveClericalSocietyMember <;> cases societyConstitutionOtherwise <;> decide

/-- Sufficient local test: fixing receivesDiaconate = true, perpetuallyProfessedReligious = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteIncardinationRoute_sufficient (definitiveClericalSocietyMember : Bool) (societyConstitutionOtherwise : Bool) :
    instituteIncardinationRoute true true definitiveClericalSocietyMember societyConstitutionOtherwise = true := by
  cases definitiveClericalSocietyMember <;> cases societyConstitutionOtherwise <;> decide

/-- [p3] Special grant route. -/
def secularInstituteIncardinationRoute (receivesDiaconate : Bool) (secularInstituteMember : Bool) (apostolicGrant : Bool) : Bool :=
  (receivesDiaconate && secularInstituteMember && apostolicGrant)

/-- Sufficient local test: fixing apostolicGrant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularInstituteIncardinationRoute_blocked (receivesDiaconate : Bool) (secularInstituteMember : Bool) :
    secularInstituteIncardinationRoute receivesDiaconate secularInstituteMember false = false := by
  cases receivesDiaconate <;> cases secularInstituteMember <;> decide

/-- [p3] Default route for secular-institute member. -/
def secularMemberParticularChurchRoute (receivesDiaconate : Bool) (secularInstituteMember : Bool) (apostolicGrant : Bool) (advancedForChurch : Bool) : Bool :=
  (receivesDiaconate && secularInstituteMember && (!apostolicGrant) && advancedForChurch)

/-- Sufficient local test: fixing advancedForChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularMemberParticularChurchRoute_blocked (receivesDiaconate : Bool) (secularInstituteMember : Bool) (apostolicGrant : Bool) :
    secularMemberParticularChurchRoute receivesDiaconate secularInstituteMember apostolicGrant false = false := by
  cases receivesDiaconate <;> cases secularInstituteMember <;> cases apostolicGrant <;> decide

end CanonLaw.BookII.Canon266

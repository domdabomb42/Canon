import Std

namespace CanonLaw.BookI.Canon16

/- Canon 16: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: source of authentic interpretive authority. -/
def authenticAuthority (legislator : Bool) (entrusted : Bool) : Bool :=
  (legislator || entrusted)

/-- Sufficient local test: fixing entrusted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem authenticAuthority_sufficient (legislator : Bool) :
    authenticAuthority legislator true = true := by
  cases legislator <;> decide

/-- §2: authentic interpretation in form of law; separate promulgation duty. -/
def sameForce (authentic : Bool) (legislativeForm : Bool) : Bool :=
  (authentic && legislativeForm)

/-- Sufficient local test: fixing legislativeForm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sameForce_blocked (authentic : Bool) :
    sameForce authentic false = false := by
  cases authentic <;> decide

/-- §2: declaratory versus innovative or doubtful interpretation; classifications must be coherent. -/
def retroactive (authentic : Bool) (legislativeForm : Bool) (merelyDeclaresCertain : Bool) (restricts : Bool) (extendsLaw : Bool) (doubtfulExplained : Bool) : Bool :=
  (authentic && legislativeForm && merelyDeclaresCertain && (!(restricts || extendsLaw || doubtfulExplained)))

/-- Sufficient local test: fixing doubtfulExplained = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retroactive_blocked (authentic : Bool) (legislativeForm : Bool) (merelyDeclaresCertain : Bool) (restricts : Bool) (extendsLaw : Bool) :
    retroactive authentic legislativeForm merelyDeclaresCertain restricts extendsLaw true = false := by
  cases authentic <;> cases legislativeForm <;> cases merelyDeclaresCertain <;> cases restricts <;> cases extendsLaw <;> decide

/-- §3: binding scope of particular interpretation, not legislative force. -/
def particularBinds (judicialOrAdministrative : Bool) (particularMatter : Bool) (targetPerson : Bool) (targetMatter : Bool) : Bool :=
  (judicialOrAdministrative && particularMatter && targetPerson && targetMatter)

/-- Sufficient local test: fixing targetMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularBinds_blocked (judicialOrAdministrative : Bool) (particularMatter : Bool) (targetPerson : Bool) :
    particularBinds judicialOrAdministrative particularMatter targetPerson false = false := by
  cases judicialOrAdministrative <;> cases particularMatter <;> cases targetPerson <;> decide

/-- §2: separate duty of promulgation. -/
def promulgationRequired (authentic : Bool) (legislativeForm : Bool) : Bool :=
  (authentic && legislativeForm)

/-- Sufficient local test: fixing legislativeForm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promulgationRequired_blocked (authentic : Bool) :
    promulgationRequired authentic false = false := by
  cases authentic <;> decide

/-- §2: restriction, expansion or resolution of doubt is not retroactive. -/
def innovativeNotRetroactive (authentic : Bool) (legislativeForm : Bool) (restricts : Bool) (extendsLaw : Bool) (doubtfulExplained : Bool) : Bool :=
  (authentic && legislativeForm && (restricts || extendsLaw || doubtfulExplained))

/-- Sufficient local test: fixing legislativeForm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem innovativeNotRetroactive_blocked (authentic : Bool) (restricts : Bool) (extendsLaw : Bool) (doubtfulExplained : Bool) :
    innovativeNotRetroactive authentic false restricts extendsLaw doubtfulExplained = false := by
  cases authentic <;> cases restricts <;> cases extendsLaw <;> cases doubtfulExplained <;> decide

/-- Sufficient local test: fixing authentic = true, legislativeForm = true, doubtfulExplained = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem innovativeNotRetroactive_sufficient (restricts : Bool) (extendsLaw : Bool) :
    innovativeNotRetroactive true true restricts extendsLaw true = true := by
  cases restricts <;> cases extendsLaw <;> decide

/-- §3: distinguishes binding particular judgment from legislation. -/
def particularNoLegislativeForce (judicialOrAdministrative : Bool) (particularMatter : Bool) : Bool :=
  (judicialOrAdministrative && particularMatter)

/-- Sufficient local test: fixing particularMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularNoLegislativeForce_blocked (judicialOrAdministrative : Bool) :
    particularNoLegislativeForce judicialOrAdministrative false = false := by
  cases judicialOrAdministrative <;> decide

end CanonLaw.BookI.Canon16

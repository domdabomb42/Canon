import Std

namespace CanonLaw.BookII.Canon400

/- Canon 400: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: visit duty; proxies separately governed. -/
def romeVisitDuty (diocesanBishop : Bool) (reportYear : Bool) (holySeeOtherwise : Bool) : Bool :=
  (diocesanBishop && reportYear && (!holySeeOtherwise))

/-- Sufficient local test: fixing holySeeOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem romeVisitDuty_blocked (diocesanBishop : Bool) (reportYear : Bool) :
    romeVisitDuty diocesanBishop reportYear true = false := by
  cases diocesanBishop <;> cases reportYear <;> decide

/-- [p2] Ordinary personal fulfillment unless impeded; listed proxies. -/
def adLiminaProxyRoute (legitimateImpediment : Bool) (coadjutor : Bool) (auxiliary : Bool) (suitableResidentDiocesanPriest : Bool) : Bool :=
  (legitimateImpediment && (coadjutor || auxiliary || suitableResidentDiocesanPriest))

/-- Sufficient local test: fixing legitimateImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adLiminaProxyRoute_blocked (coadjutor : Bool) (auxiliary : Bool) (suitableResidentDiocesanPriest : Bool) :
    adLiminaProxyRoute false coadjutor auxiliary suitableResidentDiocesanPriest = false := by
  cases coadjutor <;> cases auxiliary <;> cases suitableResidentDiocesanPriest <;> decide

/-- Sufficient local test: fixing legitimateImpediment = true, suitableResidentDiocesanPriest = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adLiminaProxyRoute_sufficient (coadjutor : Bool) (auxiliary : Bool) :
    adLiminaProxyRoute true coadjutor auxiliary true = true := by
  cases coadjutor <;> cases auxiliary <;> decide

/-- [p3] Proxy may reside in Rome. -/
def apostolicVicarProxyPermission (apostolicVicar : Bool) (proxy : Bool) : Bool :=
  (apostolicVicar && proxy)

/-- Sufficient local test: fixing proxy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicVicarProxyPermission_blocked (apostolicVicar : Bool) :
    apostolicVicarProxyPermission apostolicVicar false = false := by
  cases apostolicVicar <;> decide

/-- [p3] Not bound by the stated visit obligation. -/
def apostolicPrefectVisitExemption (apostolicPrefect : Bool) : Bool :=
  apostolicPrefect

end CanonLaw.BookII.Canon400

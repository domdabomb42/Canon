/- Independently specified scenario matrix; pending kernel execution. -/
import CanonLaw.BookIV.Canon1102
import CanonLaw.BookIV.Canon844
import CanonLaw.BookV.Canon1292
import CanonLaw.BookV.Canon1308
import CanonLaw.BookVI.Canon1323
import CanonLaw.BookVI.Canon1324
import CanonLaw.BookVII.Canon1405
import CanonLaw.BookVII.Canon1421
import CanonLaw.BookVII.Canon1673
import CanonLaw.BookVII.Canon1734
import CanonLaw.BookVII.Canon1736
import CanonLaw.BookVII.Canon1737

example : CanonLaw.BookVI.Canon1323.fearNecessityExemption false true true = false := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation false false false = false := by decide
example : CanonLaw.BookVI.Canon1323.fearNecessityExemption false true false = false := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation false false true = false := by decide
example : CanonLaw.BookVI.Canon1323.fearNecessityExemption false false true = false := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation false true false = false := by decide
example : CanonLaw.BookVI.Canon1323.fearNecessityExemption false false false = false := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation false true true = false := by decide
example : CanonLaw.BookVI.Canon1323.fearNecessityExemption true true true = true := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation true false false = false := by decide
example : CanonLaw.BookVI.Canon1323.fearNecessityExemption true true false = false := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation true false true = true := by decide
example : CanonLaw.BookVI.Canon1323.fearNecessityExemption true false true = false := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation true true false = true := by decide
example : CanonLaw.BookVI.Canon1323.fearNecessityExemption true false false = false := by decide
example : CanonLaw.BookVI.Canon1324.fearNecessityMitigation true true true = true := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption false false false = false := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation false false false = false := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption false false true = false := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation false false true = false := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption false true false = false := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation false true false = false := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption false true true = false := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation false true true = false := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption true false false = false := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation true false false = false := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption true false true = false := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation true false true = false := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption true true false = false := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation true true false = true := by decide
example : CanonLaw.BookVI.Canon1323.moderateDefenseExemption true true true = true := by decide
example : CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation true true true = false := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 0 = true := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 0 = false := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 7 = true := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 7 = false := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 15 = true := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 15 = false := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 16 = false := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 16 = true := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 17 = false := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 17 = true := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 18 = false := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 18 = false := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 19 = false := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 19 = false := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 100 = false := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 100 = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false false true true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false false true true true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true false true true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate false true true true true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false false true true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true false true true true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true false true true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true false true true true true true = true := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true false true true true true = true := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.otherChristianExchangeGate true true true true true true true true true = true := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate false true true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true false true true true = true := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true false true true = true := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.easternOrAssimilatedExchangeGate true true true true true true = true := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate false true true true true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false false false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false false false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false false true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false false true true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false true false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false true false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false true true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true false true true true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true false false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true false false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true false true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true false true true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true true false false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true true false true = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true true true false = false := by decide
example : CanonLaw.BookIV.Canon844.catholicReceivesFromOtherGate true true true true true = true := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionInvalidity true false = true := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionLiceityBar true false = true := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionInvalidity true false = true := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionLiceityBar true true = false := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionInvalidity true true = false := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionLiceityBar true false = true := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionInvalidity true true = false := by decide
example : CanonLaw.BookIV.Canon1102.pastPresentConditionLiceityBar true true = false := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired false false false = false := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired false false true = true := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired false true false = true := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired false true true = true := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired true false false = true := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired true false true = true := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired true true false = true := by decide
example : CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired true true true = true := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false false true true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false false true true true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true false true true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate false true true true true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false false true true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true false true true true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true false true true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true false false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true false false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true false true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true false true true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true true false false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true true false true = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true true true false = false := by decide
example : CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate true true true true true true = true := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate false false false = false := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate false false true = false := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate false true false = false := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate false true true = false := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate true false false = false := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate true false true = true := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate true true false = true := by decide
example : CanonLaw.BookV.Canon1308.reductionReservedAuthorityGate true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false false false false = false := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false false true false = false := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false true false false = false := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false false true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true false false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true false true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true true false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false false true true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false false false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false false true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false true false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true false true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true false false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true false true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true true false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum false true true true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false false false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false false true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false true false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false false true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true false false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true false true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true true false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true false true true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false false false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false false true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false true false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true false true true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true false false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true false false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true false true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true false true true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true true false false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true true false true = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true true true false = true := by decide
example : CanonLaw.BookVII.Canon1405.papalReservedForum true true true true true true = true := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute false false false = false := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute false false true = false := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute false true false = false := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute false true true = false := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute true false false = false := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute true false true = false := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute true true false = false := by decide
example : CanonLaw.BookVII.Canon1421.ordinaryLayCollegeRoute true true true = true := by decide
example : CanonLaw.BookVII.Canon1673.marriageCollegeCompositionGate false false = false := by decide
example : CanonLaw.BookVII.Canon1673.marriageCollegeCompositionGate false true = false := by decide
example : CanonLaw.BookVII.Canon1673.marriageCollegeCompositionGate true false = false := by decide
example : CanonLaw.BookVII.Canon1673.marriageCollegeCompositionGate true true = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 0 = true := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 0 = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 9 = true := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 9 = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 10 = true := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 10 = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 11 = false := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 11 = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 14 = false := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 14 = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 15 = false := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 15 = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 16 = false := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 16 = false := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 30 = false := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 30 = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate false false false = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate false false true = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate false true false = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate false true true = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate true false false = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate true false true = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate true true false = false := by decide
example : CanonLaw.BookVII.Canon1736.interimSuspensionGrantGate true true true = true := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false false false false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false false false true = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false false true false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false false true true = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false true false false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false true false true = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false true true false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate false true true true = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true false false false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true false false true = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true false true false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true false true true = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true true false false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true true false true = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true true true false = false := by decide
example : CanonLaw.BookVII.Canon1736.superiorInterimSuspensionRequestGate true true true true = true := by decide

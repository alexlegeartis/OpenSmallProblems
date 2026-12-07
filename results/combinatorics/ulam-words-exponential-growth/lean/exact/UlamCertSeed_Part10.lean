import UlamTable

namespace OSP.UlamExact
private def t_term14 : Table := #[39835690586,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1194,
46,
298,
158,
82,
26,
6,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_0 : checkRows (S ++ term 14) t_term14 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_4 : checkRows (S ++ term 14) t_term14 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_8 : checkRows (S ++ term 14) t_term14 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_12 : checkRows (S ++ term 14) t_term14 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_16 : checkRows (S ++ term 14) t_term14 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_20 : checkRows (S ++ term 14) t_term14 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_24 : checkRows (S ++ term 14) t_term14 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_28 : checkRows (S ++ term 14) t_term14 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term14_32 : checkRows (S ++ term 14) t_term14 32 36=true := by decide +kernel
private theorem rows_term14 : checkRows (S ++ term 14) t_term14 0 ((S ++ term 14).length+1)=true :=
  (join_rows (by decide) (by decide) rows_term14_0 (join_rows (by decide) (by decide) rows_term14_4 (join_rows (by decide) (by decide) rows_term14_8 (join_rows (by decide) (by decide) rows_term14_12 (join_rows (by decide) (by decide) rows_term14_16 (join_rows (by decide) (by decide) rows_term14_20 (join_rows (by decide) (by decide) rows_term14_24 (join_rows (by decide) (by decide) rows_term14_28 rows_term14_32))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_term14 : checkSafe (S ++ term 14) t_term14 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term14_0 : checkPrefRange (S ++ term 14) t_term14 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term14_8 : checkPrefRange (S ++ term 14) t_term14 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term14_16 : checkPrefRange (S ++ term 14) t_term14 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term14_24 : checkPrefRange (S ++ term 14) t_term14 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term14_32 : checkPrefRange (S ++ term 14) t_term14 32 36=true := by decide +kernel
private theorem pref_term14 : checkPrefixes (S ++ term 14) t_term14 = true := (join_pref (by decide) (by decide) pre_term14_0 (join_pref (by decide) (by decide) pre_term14_8 (join_pref (by decide) (by decide) pre_term14_16 (join_pref (by decide) (by decide) pre_term14_24 pre_term14_32))))
def cert_term14 : Certified (S ++ term 14) := ⟨t_term14,rows_term14,safe_term14,pref_term14⟩
end OSP.UlamExact

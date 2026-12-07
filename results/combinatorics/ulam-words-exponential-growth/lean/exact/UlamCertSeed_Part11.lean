import UlamTable

namespace OSP.UlamExact
private def t_term11 : Table := #[5475952218,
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
170,
46,
42,
30,
2,
2,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_0 : checkRows (S ++ term 11) t_term11 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_4 : checkRows (S ++ term 11) t_term11 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_8 : checkRows (S ++ term 11) t_term11 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_12 : checkRows (S ++ term 11) t_term11 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_16 : checkRows (S ++ term 11) t_term11 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_20 : checkRows (S ++ term 11) t_term11 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_24 : checkRows (S ++ term 11) t_term11 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_28 : checkRows (S ++ term 11) t_term11 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term11_32 : checkRows (S ++ term 11) t_term11 32 33=true := by decide +kernel
private theorem rows_term11 : checkRows (S ++ term 11) t_term11 0 ((S ++ term 11).length+1)=true :=
  (join_rows (by decide) (by decide) rows_term11_0 (join_rows (by decide) (by decide) rows_term11_4 (join_rows (by decide) (by decide) rows_term11_8 (join_rows (by decide) (by decide) rows_term11_12 (join_rows (by decide) (by decide) rows_term11_16 (join_rows (by decide) (by decide) rows_term11_20 (join_rows (by decide) (by decide) rows_term11_24 (join_rows (by decide) (by decide) rows_term11_28 rows_term11_32))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_term11 : checkSafe (S ++ term 11) t_term11 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term11_0 : checkPrefRange (S ++ term 11) t_term11 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term11_8 : checkPrefRange (S ++ term 11) t_term11 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term11_16 : checkPrefRange (S ++ term 11) t_term11 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term11_24 : checkPrefRange (S ++ term 11) t_term11 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term11_32 : checkPrefRange (S ++ term 11) t_term11 32 33=true := by decide +kernel
private theorem pref_term11 : checkPrefixes (S ++ term 11) t_term11 = true := (join_pref (by decide) (by decide) pre_term11_0 (join_pref (by decide) (by decide) pre_term11_8 (join_pref (by decide) (by decide) pre_term11_16 (join_pref (by decide) (by decide) pre_term11_24 pre_term11_32))))
def cert_term11 : Certified (S ++ term 11) := ⟨t_term11,rows_term11,safe_term11,pref_term11⟩
end OSP.UlamExact

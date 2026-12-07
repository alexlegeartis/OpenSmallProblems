import UlamTable

namespace OSP.UlamExact
private def t_ret2 : Table := #[41965779809145742938,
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
426,
46,
106,
14,
26,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_0 : checkRows (rep 2 ++ qshort 2) t_ret2 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_4 : checkRows (rep 2 ++ qshort 2) t_ret2 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_8 : checkRows (rep 2 ++ qshort 2) t_ret2 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_12 : checkRows (rep 2 ++ qshort 2) t_ret2 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_16 : checkRows (rep 2 ++ qshort 2) t_ret2 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_20 : checkRows (rep 2 ++ qshort 2) t_ret2 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_24 : checkRows (rep 2 ++ qshort 2) t_ret2 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_28 : checkRows (rep 2 ++ qshort 2) t_ret2 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_32 : checkRows (rep 2 ++ qshort 2) t_ret2 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_36 : checkRows (rep 2 ++ qshort 2) t_ret2 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_40 : checkRows (rep 2 ++ qshort 2) t_ret2 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_44 : checkRows (rep 2 ++ qshort 2) t_ret2 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_48 : checkRows (rep 2 ++ qshort 2) t_ret2 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_52 : checkRows (rep 2 ++ qshort 2) t_ret2 52 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_56 : checkRows (rep 2 ++ qshort 2) t_ret2 56 60=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_60 : checkRows (rep 2 ++ qshort 2) t_ret2 60 64=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret2_64 : checkRows (rep 2 ++ qshort 2) t_ret2 64 66=true := by decide +kernel
private theorem rows_ret2 : checkRows (rep 2 ++ qshort 2) t_ret2 0 ((rep 2 ++ qshort 2).length+1)=true :=
  (join_rows (by decide) (by decide) rows_ret2_0 (join_rows (by decide) (by decide) rows_ret2_4 (join_rows (by decide) (by decide) rows_ret2_8 (join_rows (by decide) (by decide) rows_ret2_12 (join_rows (by decide) (by decide) rows_ret2_16 (join_rows (by decide) (by decide) rows_ret2_20 (join_rows (by decide) (by decide) rows_ret2_24 (join_rows (by decide) (by decide) rows_ret2_28 (join_rows (by decide) (by decide) rows_ret2_32 (join_rows (by decide) (by decide) rows_ret2_36 (join_rows (by decide) (by decide) rows_ret2_40 (join_rows (by decide) (by decide) rows_ret2_44 (join_rows (by decide) (by decide) rows_ret2_48 (join_rows (by decide) (by decide) rows_ret2_52 (join_rows (by decide) (by decide) rows_ret2_56 (join_rows (by decide) (by decide) rows_ret2_60 rows_ret2_64))))))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_ret2 : checkSafe (rep 2 ++ qshort 2) t_ret2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_0 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_8 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_16 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_24 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_32 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_40 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_48 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 48 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_56 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 56 64=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret2_64 : checkPrefRange (rep 2 ++ qshort 2) t_ret2 64 66=true := by decide +kernel
private theorem pref_ret2 : checkPrefixes (rep 2 ++ qshort 2) t_ret2 = true := (join_pref (by decide) (by decide) pre_ret2_0 (join_pref (by decide) (by decide) pre_ret2_8 (join_pref (by decide) (by decide) pre_ret2_16 (join_pref (by decide) (by decide) pre_ret2_24 (join_pref (by decide) (by decide) pre_ret2_32 (join_pref (by decide) (by decide) pre_ret2_40 (join_pref (by decide) (by decide) pre_ret2_48 (join_pref (by decide) (by decide) pre_ret2_56 pre_ret2_64))))))))
def cert_ret2 : Certified (rep 2 ++ qshort 2) := ⟨t_ret2,rows_ret2,safe_ret2,pref_ret2⟩
end OSP.UlamExact

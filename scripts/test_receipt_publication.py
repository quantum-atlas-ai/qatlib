"""No network or production credentials; test exact Public exposure and immutable writes."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import receipt_publication as p
import public_receipt as signed


class PublicationContractTest(unittest.TestCase):
    def setUp(self):
        self.rev = "a"*40
        self.tree = "b"*40
        self.commit = {"sha": self.rev, "tree": {"sha": self.tree}}

    def test_public_main_or_exact_same_repository_branch(self):
        for branch in ("", "next/release-candidate"):
            with patch.object(p,"public_api",side_effect=[{"object":{"sha":self.rev}},self.commit]) as get:
                self.assertEqual(p.confirm_exposure(self.rev,"",branch),self.tree)
            self.assertEqual(get.call_args_list[0].args[0],"git/ref/heads/"+(branch or "main"))
        with patch.object(p,"public_api",return_value={"object":{"sha":"c"*40}}):
            with self.assertRaises(ValueError):
                p.confirm_exposure(self.rev)
        with self.assertRaises(ValueError):
            p.confirm_exposure(self.rev,"","../other")

    def test_public_pr_must_be_open_same_repository_exact_head(self):
        pr={"number":12,"state":"open","head":{"sha":self.rev,"repo":{"full_name":signed.PUBLIC}},
            "base":{"ref":"main","repo":{"full_name":signed.PUBLIC}}}
        with patch.object(p,"public_api",side_effect=[pr,self.commit]):
            self.assertEqual(p.confirm_exposure(self.rev,"12"),self.tree)
        for bad in ({**pr,"state":"closed"},{**pr,"head":{**pr["head"],"sha":"c"*40}},
                    {**pr,"head":{**pr["head"],"repo":{"full_name":"example/fork"}}}):
            with patch.object(p,"public_api",return_value=bad),self.assertRaises(ValueError):
                p.confirm_exposure(self.rev,"12")

    def test_immutable_write_and_readback_no_credential_in_argv(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);local=root/"receipt.json";local.write_bytes(b"fixture")
            remote={}
            calls=[]
            def curl(argv,**kwargs):
                calls.append(argv)
                self.assertNotIn("fixture:credential",argv)
                self.assertIn("--config",argv)
                if "--upload-file" in argv:
                    self.assertIn("If-None-Match: *",argv)
                    remote["content"]=Path(argv[argv.index("--upload-file")+1]).read_bytes()
                    return subprocess.CompletedProcess(argv,0,stdout="",stderr="")
                path=Path(argv[argv.index("--output")+1])
                if "content" not in remote:
                    return subprocess.CompletedProcess(argv,0,stdout="404",stderr="")
                path.write_bytes(remote["content"])
                return subprocess.CompletedProcess(argv,0,stdout="200",stderr="")
            with patch.dict(p.os.environ,{"LAKE_CACHE_KEY":"fixture:credential"}),patch.object(p.subprocess,"run",side_effect=curl):
                p.publish_file(local,self.tree,"receipt.json",root)
                self.assertEqual(remote["content"],b"fixture")
                self.assertEqual(sum("--upload-file" in x for x in calls),1)
                p.publish_file(local,self.tree,"receipt.json",root)
                self.assertEqual(sum("--upload-file" in x for x in calls),1)
                local.write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError,"immutable receipt"):
                    p.publish_file(local,self.tree,"receipt.json",root)


if __name__=="__main__":
    unittest.main()
